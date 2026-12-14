-- Prove2me | solution 1 for BBAbelianDecomp.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:14:19.659343+00:00
-- url     : https://prove2.me/submissions/159a8925-6e80-41f1-a97a-8dcd68a8dfb2

import Mathlib
import Definitions.hex_30.hex_d1.Def_BBAbelianDecomp_Extension

open BBAbelianDecomp

namespace P2M_66542412

open BBAbelianDecomp

lemma phaseCyc_eq {r : ℕ} (N : Fin r → ℕ) [∀ i, NeZero (N i)] (η x : (i : Fin r) → ZMod (N i)) :
    phaseCyc N η x = ∑ i, ZMod.toAddCircle (η i * x i) := by
  unfold phaseCyc
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ZMod.toAddCircle_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

lemma pairT_add {ι : Type*} [Fintype ι] (v v' : ι → UnitAddCircle) (t : ι → ℤ) :
    pairT (v + v') t = pairT v t + pairT v' t := by
  simp [pairT, smul_add, Finset.sum_add_distrib]

lemma pairT_sub {ι : Type*} [Fintype ι] (v v' : ι → UnitAddCircle) (t : ι → ℤ) :
    pairT (v - v') t = pairT v t - pairT v' t := by
  simp [pairT, smul_sub, Finset.sum_sub_distrib]

lemma pairT_zero_left {ι : Type*} [Fintype ι] (t : ι → ℤ) :
    pairT (0 : ι → UnitAddCircle) t = 0 := by
  simp [pairT]

lemma pairT_add_right {ι : Type*} [Fintype ι] (v : ι → UnitAddCircle) (t t' : ι → ℤ) :
    pairT v (t + t') = pairT v t + pairT v t' := by
  simp [pairT, add_smul, Finset.sum_add_distrib]

lemma torsion_eq_toAddCircle {n : ℕ} [NeZero n] (θ : UnitAddCircle) (h : n • θ = 0) :
    ∃ j : ZMod n, ZMod.toAddCircle j = θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H r =>
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨(k : ZMod n), ?_⟩
    rw [ZMod.toAddCircle_intCast]
    congr 1
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hk
    rw [hk]
    field_simp

variable {G : Type*} [AddCommGroup G]

lemma exists_ext (S : ExtSetup G) (v : S.Idx → UnitAddCircle) (hv : v ∈ dualClasses S.L) :
    ∃ ψ : G →+ UnitAddCircle, ∀ t, ψ (S.Phi t) = pairT v t := by
  let pv : (S.Idx → ℤ) →+ UnitAddCircle :=
    { toFun := fun t => pairT v t
      map_zero' := by simp [pairT]
      map_add' := fun a b => pairT_add_right v a b }
  have hker : S.Phi.ker ≤ pv.ker := fun t ht => hv t ht
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift S.Phi) (QuotientAddGroup.kerLift_injective _)
    (QuotientAddGroup.lift S.Phi.ker pv hker)
  refine ⟨ψ, fun t => ?_⟩
  have := DFunLike.congr_fun hψ (QuotientAddGroup.mk t)
  simpa [pv] using this

end P2M_66542412

open P2M_66542412 in
theorem solution (G : Type*) [AddCommGroup G] [Finite G] (S : ExtSetup G) (hS : S.Valid) :
    (∀ c ∈ S.Pperp, c.2 ∈ dualClasses S.L) ∧
      (∀ c ∈ S.Pperp, ∀ c' ∈ S.Pperp, c + c' ∈ S.Pperp ∧ (c + c').2 = c.2 + c'.2) ∧
      (∀ v ∈ dualClasses S.L, ∃ η : S.Cyc, (η, v) ∈ S.Pperp) ∧
      S.Pperp.Finite ∧
      ∀ v₀ ∈ dualClasses S.L,
        ((S.Pperp ∩ {c | c.2 = v₀}).ncard : ℝ) / (S.Pperp.ncard : ℝ) =
          1 / ((dualClasses S.L).ncard : ℝ) := by
  have hN : ∀ i, NeZero (S.N i) := fun i => ⟨by have := (hS.1 i).1; omega⟩
  -- (a)
  have ha : ∀ c ∈ S.Pperp, c.2 ∈ dualClasses S.L := by
    intro c hc t ht
    have hP : ((0 : S.Cyc), t) ∈ S.P := by
      show S.Psi 0 t = 0
      simp only [ExtSetup.Psi, Pi.zero_apply, ZMod.val_zero, zero_smul, Finset.sum_const_zero,
        zero_add]
      exact ht
    have := hc _ hP
    simpa [phaseCyc_eq] using this
  -- closure properties
  have hadd : ∀ c ∈ S.Pperp, ∀ c' ∈ S.Pperp, c + c' ∈ S.Pperp := by
    intro c hc c' hc' p hp
    have h1 := hc p hp
    have h2 := hc' p hp
    rw [phaseCyc_eq] at h1 h2 ⊢
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, map_add,
      Finset.sum_add_distrib, pairT_add]
    rw [add_add_add_comm, h1, h2, add_zero]
  have hsub : ∀ c ∈ S.Pperp, ∀ c' ∈ S.Pperp, c - c' ∈ S.Pperp := by
    intro c hc c' hc' p hp
    have h1 := hc p hp
    have h2 := hc' p hp
    rw [phaseCyc_eq] at h1 h2 ⊢
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_mul, map_sub,
      Finset.sum_sub_distrib, pairT_sub]
    rw [sub_add_sub_comm, h1, h2, sub_zero]
  have hzero : (0 : S.Cyc × (S.Idx → UnitAddCircle)) ∈ S.Pperp := by
    intro p hp
    simp [phaseCyc_eq, pairT]
  -- (c)
  have hc : ∀ v ∈ dualClasses S.L, ∃ η : S.Cyc, (η, v) ∈ S.Pperp := by
    intro v hv
    obtain ⟨ψ, hψ⟩ := exists_ext S v hv
    have htor : ∀ i, (S.N i) • ψ (S.y i) = 0 := by
      intro i
      rw [← map_nsmul, ← (hS.1 i).2, addOrderOf_nsmul_eq_zero, map_zero]
    choose η hη using fun i => torsion_eq_toAddCircle (ψ (S.y i)) (htor i)
    refine ⟨η, ?_⟩
    intro p hp
    have hp' : ∑ i, (p.1 i).val • S.y i + S.Phi p.2 = 0 := hp
    rw [phaseCyc_eq]
    have : ∑ i, ZMod.toAddCircle (η i * p.1 i) = ψ (∑ i, (p.1 i).val • S.y i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_nsmul, ← hη i, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
    simp only
    rw [this, ← hψ, ← map_add, hp', map_zero]
  -- (d)
  have hDfin : (dualClasses S.L).Finite := by
    set n := Nat.card G with hn
    have hnpos : 0 < n := Nat.card_pos
    refine Set.Finite.subset (Set.Finite.pi (t := fun _ => {θ : UnitAddCircle | n • θ = 0})
      (fun _ => AddCircle.finite_torsion 1 hnpos)) ?_
    intro v hv k _
    have hmem : (Pi.single k (n : ℤ) : S.Idx → ℤ) ∈ S.L := by
      show S.Phi (Pi.single k (n : ℤ)) = 0
      simp only [ExtSetup.Phi, evalHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Finset.sum_eq_single k]
      · simp only [Pi.single_eq_same, natCast_zsmul]
        exact card_nsmul_eq_zero'
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    have := hv _ hmem
    simp only [pairT] at this
    rw [Finset.sum_eq_single k] at this
    · simpa [natCast_zsmul] using this
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hPfin : S.Pperp.Finite := by
    refine Set.Finite.subset (Set.Finite.prod (Set.finite_univ (α := S.Cyc)) hDfin) ?_
    intro c hcP
    exact ⟨Set.mem_univ _, ha c hcP⟩
  refine ⟨ha, fun c hc c' hc' => ⟨hadd c hc c' hc', rfl⟩, hc, hPfin, ?_⟩
  -- (e)
  intro v₀ hv₀
  set D := dualClasses S.L with hD
  set F : (S.Idx → UnitAddCircle) → Set (S.Cyc × (S.Idx → UnitAddCircle)) :=
    fun v => S.Pperp ∩ {c | c.2 = v} with hF
  have hfib : ∀ v ∈ D, (F v).ncard = (F 0).ncard := by
    intro v hv
    obtain ⟨η₀, h₀⟩ := hc v hv
    have himg : (fun c => c - (η₀, v)) '' (F v) = F 0 := by
      ext d
      constructor
      · rintro ⟨c, ⟨hcP, hc2⟩, rfl⟩
        refine ⟨hsub _ hcP _ h₀, ?_⟩
        simp only [Set.mem_ofPred_eq] at hc2 ⊢
        simp [hc2]
      · rintro ⟨hdP, hd2⟩
        refine ⟨d + (η₀, v), ⟨hadd _ hdP _ h₀, ?_⟩, by simp⟩
        simp only [Set.mem_ofPred_eq] at hd2 ⊢
        simp [hd2]
    rw [← himg, Set.ncard_image_of_injective _ (sub_left_injective)]
  have hsum : S.Pperp.ncard = D.ncard * (F 0).ncard := by
    classical
    rw [Set.ncard_eq_toFinset_card _ hPfin, Set.ncard_eq_toFinset_card _ hDfin]
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := hDfin.toFinset)
      (by intro c hc; exact (Set.Finite.mem_toFinset hDfin).mpr (ha c ((Set.Finite.mem_toFinset hPfin).mp hc)))]
    refine Finset.sum_const_nat ?_
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv
    rw [← hfib v hv, Set.ncard_eq_toFinset_card _ (hPfin.subset Set.inter_subset_left)]
    congr 1
    ext c
    simp
  rw [hfib v₀ hv₀, hsum]
  have hF0pos : 0 < (F 0).ncard :=
    (Set.ncard_pos (hPfin.subset Set.inter_subset_left)).mpr ⟨0, hzero, rfl⟩
  have hDpos : 0 < D.ncard := (Set.ncard_pos hDfin).mpr ⟨0, fun t _ => pairT_zero_left t⟩
  have h1 : ((F 0).ncard : ℝ) ≠ 0 := by positivity
  have h2 : (D.ncard : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
