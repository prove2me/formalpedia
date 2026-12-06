-- Prove2me | solution 1 for ssc_csp_tensor
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:13.044347+00:00
-- url     : https://prove2.me/submissions/4e949f0f-1c13-4d98-a43d-4a5e82e52fa4

import Definitions.hex_26.hex_99.Def_SscCsp
private theorem agreeOn {α : Type} (xs : List α) (f : α → Bool) :
    Ssc.Entry.equal.eval (xs.map f) = true ↔ ∀ a ∈ xs, ∀ b ∈ xs, f a = f b := by
  cases xs with
  | nil => simp [Ssc.Entry.eval]
  | cons x xs =>
    simp only [List.map_cons, Ssc.Entry.eval, List.headD_cons, List.all_eq_true,
      List.mem_cons, List.mem_map, beq_iff_eq]
    constructor
    · intro h a ha b hb
      apply Eq.trans (h (f a) ?_) (h (f b) ?_).symm
      · rcases ha with rfl | ha
        · exact Or.inl rfl
        · exact Or.inr ⟨a, ha, rfl⟩
      · rcases hb with rfl | hb
        · exact Or.inl rfl
        · exact Or.inr ⟨b, hb, rfl⟩
    · intro h v hv
      rcases hv with rfl | ⟨a, ha, rfl⟩
      · rfl
      · exact h a (Or.inr ha) x (Or.inl rfl)

theorem solution {n p e : ℕ} (I : Ssc.IncidenceCsp n p e) :
    Ssc.CspSat I ↔ Ssc.contraction (Ssc.incidenceNetwork I) % 2^(e+1) ≠ 0 := by
  classical
  let G := Ssc.incidenceNetwork I
  have leftMem (i : Fin e) (v : Fin n) :
      i ∈ Ssc.leftEdges G v ↔ (I.endpoints i).1 = v := by
    simp [Ssc.leftEdges, G, Ssc.incidenceNetwork]
  have hbound : Ssc.contraction G < 2^(e+1) := by
    have hle : Ssc.contraction G ≤ 2^e := by
      simpa [Ssc.contraction] using (Finset.card_filter_le Finset.univ
        (fun x : Fin e → Bool => Ssc.entryOK G x = true))
    have hpow : 0 < 2^e := Nat.two_pow_pos e
    rw [pow_succ]
    omega
  change Ssc.CspSat I ↔ Ssc.contraction G % 2^(e+1) ≠ 0
  rw [Nat.mod_eq_of_lt hbound, ← Nat.pos_iff_ne_zero, Ssc.contraction, Finset.card_pos]
  constructor
  · rintro ⟨a, ha⟩
    let x := fun i : Fin e => a (I.endpoints i).1
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨List.all_eq_true.mpr (fun v _ => ?_), List.all_eq_true.mpr (fun j _ => ha j)⟩
    apply (agreeOn _ x).mpr
    intro i hi j hj
    exact congrArg a (((leftMem _ _).mp hi).trans ((leftMem _ _).mp hj).symm)
  · rintro ⟨x, hx⟩
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hx).2
    let occurs (v : Fin n) := ∃ i : Fin e, (I.endpoints i).1 = v
    let a := fun v : Fin n => if h : occurs v then x (Classical.choose h) else false
    have wire (i : Fin e) : a (I.endpoints i).1 = x i := by
      have ex : occurs (I.endpoints i).1 := ⟨i, rfl⟩
      dsimp [a]
      rw [dif_pos ex]
      have eq := (agreeOn (Ssc.leftEdges G (I.endpoints i).1) x).mp
        (List.all_eq_true.mp hl _ (List.mem_finRange _))
      exact eq _ ((leftMem _ _).mpr (Classical.choose_spec ex)) i ((leftMem _ _).mpr rfl)
    refine ⟨a, fun j => ?_⟩
    have same : (fun i : Fin e => a (I.endpoints i).1) = x := funext wire
    rw [same]
    exact List.all_eq_true.mp hr j (List.mem_finRange _)
