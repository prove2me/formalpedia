-- Prove2me | solution 1 for ssc_d1_group_packet_entries
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:06.71733+00:00
-- url     : https://prove2.me/submissions/6f9e374c-e94c-443b-b768-f0000b3c1693

import Definitions.hex_72.hex_8b.Def_SscPacketEvaluation
import Theorems.hex_44.hex_7f.Thm_ssc_d1_fiber_coefficient
import Theorems.hex_a4.hex_ba.Thm_ssc_d1_packet_coefficient
private theorem affineRestrict {Z R K : Type} [Fintype Z] [CommRing R] [DecidableEq K] (key : Z → K)
    (k : K) (read : Bool) (c : R) (q : Z → R) (supported : ∀ z, key z≠k → q z=0) :
    Ssc.D1.selector read (MvPolynomial.C c + ∑ z, MvPolynomial.C (q z)*MvPolynomial.X z) =
      MvPolynomial.rename Subtype.val (Ssc.D1.affineRow (σ:={z : Z // key z=k}) (Ssc.D1.selector read c,
        fun z => if read then q z.val else -q z.val)) := by
  classical
  let f := fun z : Z => MvPolynomial.C (q z)*MvPolynomial.X z
  let S := Finset.univ.filter (fun z => key z=k)
  have fiber : ∑ z : {z : Z // key z=k}, f z.val=∑ z, f z := by
    rw [←Finset.sum_subtype S (fun _ => by simp [S]) f]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z _ no
    have h : key z≠k := by simpa [S] using no
    simp [f,supported z h]
  dsimp [f] at fiber
  cases read <;> simp [Ssc.D1.selector,Ssc.D1.affineRow,map_sum,fiber,Finset.sum_neg_distrib]
  all_goals ring

private theorem blockPoly {K R : Type} [Fintype K] [DecidableEq K] [CommRing R] {n a r p : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (W : Fin n → Fin n → R) (Q : Fin n → L.Addresses → ℕ → R)
    (g : Fin r) (v : Fin (Ssc.D1.localSize L.rowSide L.colSide g))
    (supported : ∀ e t, (L.place e).1≠t.1 → ∀ b, Q e t b=0) :
    (∏ j : Fin (Ssc.D1.portsIn L.rowSide g).card,
      Ssc.D1.selector (Ssc.D1.groupedRead L.rowSide L.colSide g j v)
        (MvPolynomial.C (L.localTerm W g j v)+∑ m : Ssc.D1.Incoming (L.counts p) g,
          MvPolynomial.C (L.coefficients Q g j m)*MvPolynomial.X m)) =
    ∏ k : K, MvPolynomial.rename Subtype.val
      (((L.packetRows p W Q g k v).map Ssc.D1.affineRow).prod) := by
  classical
  rw [←Finset.prod_fiberwise Finset.univ (L.rowPacket g)]
  apply Finset.prod_congr rfl
  intro k _
  let list := (List.finRange (Ssc.D1.portsIn L.rowSide g).card).filter (fun j => decide (L.rowPacket g j=k))
  let S := Finset.univ.filter (fun j => L.rowPacket g j=k)
  have listed : list.toFinset=S := by ext j; simp [list,S]
  have unroll :
      ((L.packetRows p W Q g k v).map Ssc.D1.affineRow).prod =
        S.prod (fun j => Ssc.D1.affineRow (L.packetAffine (p:=p) W Q g k v j)) := by
    unfold Ssc.D1.TileLayout.packetRows
    rw [List.map_map,←listed]
    exact (List.prod_toFinset _ ((List.nodup_finRange _).filter _)).symm
  rw [unroll,map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  apply affineRestrict
  intro m outside
  have h : (L.place (Ssc.D1.groupedPosition L.rowSide ⟨g,j⟩)).1≠(L.address g m.1 m.2).1.1 := fun eq =>
    outside (eq.symm.trans (Finset.mem_filter.mp hj).2)
  exact supported _ _ h _

theorem solution {K R : Type} [Fintype K] [DecidableEq K] [CommRing R] {n a r p : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (W : Fin n → Fin n → R) (Q : Fin n → L.Addresses → ℕ → R)
    (retained : ∀ g, Fin (Ssc.D1.localSize L.rowSide L.colSide g) → R)
    (supported : ∀ e t, (L.place e).1≠t.1 → ∀ b, Q e t b=0)
    (β : Ssc.D1.ModeCode (L.counts p) p) (g : Fin r) :
    let P := Ssc.D1.groupedRows (fun t => (Ssc.D1.portsIn L.rowSide t).card) retained
      (Ssc.D1.groupedRead L.rowSide L.colSide) (L.localTerm W) (L.coefficients (p:=p) Q)
    Ssc.D1.codedChild P (L.sources p) β g = ∑ x : Fin (L.edgeCount g) → Bool,
      retained g (L.childBits g x) * ∏ k : K, L.packetScalar W Q g β k (L.childBits g x) := by
  classical
  dsimp only [Ssc.D1.codedChild]
  apply Fintype.sum_equiv (L.childBits g).symm
  intro v
  rw [Equiv.apply_symm_apply]
  dsimp only [Ssc.D1.groupedRows]
  rw [MvPolynomial.coeff_C_mul,blockPoly L W Q g v supported,ssc_d1_fiber_coefficient,mul_assoc]
  congr 1
  let S := fun k => ((Finset.univ : Finset (L.Outgoing p g)).filter (fun m => L.sourcePacket g m=k)).prod
    (L.sourcePower (R:=R) g β v)
  have sources : (∏ t, ∏ z : Fin (L.counts p t g), L.sources (R:=R) p t g z v^(β t ⟨g,z⟩).val)=∏ k, S k :=
    (Fintype.prod_sigma (L.sourcePower (R:=R) g β v)).symm.trans
      (Finset.prod_fiberwise Finset.univ (L.sourcePacket g) (L.sourcePower (R:=R) g β v)).symm
  rw [sources,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  unfold Ssc.D1.TileLayout.packetScalar
  congr 1
  exact (ssc_d1_packet_coefficient (L.packetRows p W Q g k v)
    (Finsupp.equivFunOnFinite.symm (fun m => (β g m.val).val))).symm
