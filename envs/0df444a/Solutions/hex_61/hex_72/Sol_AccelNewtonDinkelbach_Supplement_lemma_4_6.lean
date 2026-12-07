-- Prove2me | solution 1 for AccelNewtonDinkelbach.Supplement.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:48:05.85141+00:00
-- url     : https://prove2.me/submissions/5f3ac3ba-80ae-43a4-be33-7800c8ff8805

import Mathlib
import Definitions.hex_3a.hex_9e.Def_AccelNewtonDinkelbach_Supplement_M2VPICycles
import Definitions.hex_10.hex_99.Def_AccelNewtonDinkelbach_Supplement_M2VPIFractional

open AccelNewtonDinkelbach
open AccelNewtonDinkelbach.Supplement

set_option autoImplicit false

/-- **Lemma 4.6 (when the parametric LP has value `−∞`).**
Dadush, Koh, Natura, Végh, arXiv:2004.08634v4, Lemma 4.6, p.13.
All cycles, bicycles, and paths are restricted to the active graph with the outgoing arcs of `u`
removed. -/
theorem solution {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (δ : ℝ) :
    M.paramF A u δ = ⊥ ↔
      (∃ x, M.InD A u x) ∧
      let B := fun e => A e ∧ M.tail e ≠ u
      (M.HasNegativeUnitGainCycle B ∨ M.HasNegativeBicycle B ∨
        M.HasDeltaNegativeGeneratingCycle B δ u) := by
          classical
          -- basic list lemmas
          have hgpos : ∀ l : List (Fin m), 0 < M2VPI.Walk.gain M l := by
            intro l; induction l with
            | nil => simp [M2VPI.Walk.gain]
            | cons a es ih => simp only [M2VPI.Walk.gain]; exact mul_pos (M.gain_pos a) ih
          have hcostApp : ∀ l1 l2 : List (Fin m), M2VPI.Walk.cost M (l1 ++ l2) =
              M2VPI.Walk.cost M l1 + M2VPI.Walk.gain M l1 * M2VPI.Walk.cost M l2 := by
            intro l1 l2; induction l1 with
            | nil => simp [M2VPI.Walk.cost, M2VPI.Walk.gain]
            | cons a es ih => simp only [List.cons_append, M2VPI.Walk.cost, M2VPI.Walk.gain, ih]; ring
          have hgainApp : ∀ l1 l2 : List (Fin m), M2VPI.Walk.gain M (l1 ++ l2) =
              M2VPI.Walk.gain M l1 * M2VPI.Walk.gain M l2 := by
            intro l1 l2; induction l1 with
            | nil => simp [M2VPI.Walk.gain]
            | cons a es ih => simp only [List.cons_append, M2VPI.Walk.gain, ih]; ring
          have hvlen : ∀ (l : List (Fin m)) (s : Fin n), (M2VPI.Walk.verticesFrom M s l).length = l.length + 1 := by
            intro l; induction l with
            | nil => intro s; simp [M2VPI.Walk.verticesFrom]
            | cons a es ih => intro s; simp [M2VPI.Walk.verticesFrom, ih]
          have hvne : ∀ (l : List (Fin m)) (s : Fin n), M2VPI.Walk.verticesFrom M s l ≠ [] := by
            intro l s; cases l <;> simp [M2VPI.Walk.verticesFrom]
          have hvApp : ∀ (l1 l2 : List (Fin m)) (s f : Fin n), M.IsWalkEdges s f l1 →
              M2VPI.Walk.verticesFrom M s (l1 ++ l2) =
                (M2VPI.Walk.verticesFrom M s l1).dropLast ++ M2VPI.Walk.verticesFrom M f l2 := by
            intro l1 l2; induction l1 with
            | nil => intro s f h; simp only [M2VPI.IsWalkEdges] at h; subst h; simp [M2VPI.Walk.verticesFrom]
            | cons a es ih =>
              intro s f h
              simp only [M2VPI.IsWalkEdges] at h
              simp only [List.cons_append, M2VPI.Walk.verticesFrom]
              rw [List.dropLast_cons_of_ne_nil (hvne _ _), ih _ _ h.2]; simp
          have hsplit : ∀ (l : List (Fin m)) (s f x : Fin n), M.IsWalkEdges s f l →
              x ∈ M2VPI.Walk.verticesFrom M s l → ∃ l1 l2, l = l1 ++ l2 ∧ M.IsWalkEdges s x l1 ∧
                M.IsWalkEdges x f l2 := by
            intro l; induction l with
            | nil =>
              intro s f x h hx
              simp only [M2VPI.IsWalkEdges] at h
              simp [M2VPI.Walk.verticesFrom] at hx
              subst hx; subst h
              exact ⟨[], [], rfl, rfl, rfl⟩
            | cons a es ih =>
              intro s f x h hx
              simp only [M2VPI.IsWalkEdges] at h
              simp only [M2VPI.Walk.verticesFrom, List.mem_cons] at hx
              rcases hx with hx | hx
              · subst hx; exact ⟨[], a :: es, rfl, rfl, h.1, h.2⟩
              · obtain ⟨l1, l2, h1, h2, h3⟩ := ih _ _ _ h.2 hx
                exact ⟨a :: l1, l2, by simp [h1], ⟨h.1, h2⟩, h3⟩
          have hplen : ∀ (l : List (Fin m)) (s : Fin n), (M2VPI.Walk.verticesFrom M s l).Nodup → l.length ≤ n := by
            intro l s h
            have := h.length_le_card
            rw [hvlen, Fintype.card_fin] at this; omega
          have hclen : ∀ (l : List (Fin m)) (s : Fin n), (M2VPI.Walk.verticesFrom M s l).dropLast.Nodup → l.length ≤ n := by
            intro l s h
            have := h.length_le_card
            rw [List.length_dropLast, hvlen, Fintype.card_fin] at this; omega
          -- linearity
          have hlinO : ∀ (a0 a b c : ℝ) (x0 x y z : Fin m → ℝ) (v : Fin n),
              M.outgoingMass A (fun e => a0 * x0 e + a * x e + b * y e + c * z e) v =
                a0 * M.outgoingMass A x0 v + a * M.outgoingMass A x v + b * M.outgoingMass A y v
                  + c * M.outgoingMass A z v := by
            intro a0 a b c x0 x y z v
            simp only [M2VPI.outgoingMass, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl ?_; intro e _; split_ifs <;> ring
          have hlinI : ∀ (a0 a b c : ℝ) (x0 x y z : Fin m → ℝ) (v : Fin n),
              M.incomingGainMass A (fun e => a0 * x0 e + a * x e + b * y e + c * z e) v =
                a0 * M.incomingGainMass A x0 v + a * M.incomingGainMass A x v + b * M.incomingGainMass A y v
                  + c * M.incomingGainMass A z v := by
            intro a0 a b c x0 x y z v
            simp only [M2VPI.incomingGainMass, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl ?_; intro e _; split_ifs <;> ring
          have hlinC : ∀ (a0 a b c : ℝ) (x0 x y z : Fin m → ℝ),
              M.flowCost A (fun e => a0 * x0 e + a * x e + b * y e + c * z e) =
                a0 * M.flowCost A x0 + a * M.flowCost A x + b * M.flowCost A y
                  + c * M.flowCost A z := by
            intro a0 a b c x0 x y z
            simp only [M2VPI.flowCost, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl ?_; intro e _; split_ifs <;> ring
          have hnet : ∀ (x : Fin m → ℝ) (v : Fin n), M.netFlow A x v =
              M.outgoingMass A x v - M.incomingGainMass A x v := fun _ _ => rfl
          -- flows of walks
          have hW : ∀ (l : List (Fin m)) (s f : Fin n), M.IsWalkEdges s f l →
              (∀ e ∈ l, A e ∧ M.tail e ≠ u) → ∃ x : Fin m → ℝ, (∀ e, 0 ≤ x e) ∧
                M.outgoingMass A x u = 0 ∧
                (∀ v, M.netFlow A x v = (if v = s then 1 else 0) - M2VPI.Walk.gain M l * (if v = f then 1 else 0)) ∧
                M.flowCost A x = M2VPI.Walk.cost M l := by
            intro l; induction l with
            | nil =>
              intro s f h _
              simp only [M2VPI.IsWalkEdges] at h; subst h
              refine ⟨fun _ => 0, fun _ => le_rfl, ?_, ?_, ?_⟩
              · simp [M2VPI.outgoingMass]
              · intro v; simp [hnet, M2VPI.outgoingMass, M2VPI.incomingGainMass, M2VPI.Walk.gain]
              · simp [M2VPI.flowCost, M2VPI.Walk.cost]
            | cons a es ih =>
              intro s f h hB
              simp only [M2VPI.IsWalkEdges] at h
              obtain ⟨x', hx'0, hx'o, hx'n, hx'c⟩ := ih _ _ h.2 (fun e he => hB e (List.mem_cons_of_mem _ he))
              have hBa := hB a (by simp)
              set ind : Fin m → ℝ := fun e => if e = a then 1 else 0 with hind
              have hoI : ∀ v, M.outgoingMass A ind v = if v = s then 1 else 0 := by
                intro v
                simp only [M2VPI.outgoingMass]
                rw [Finset.sum_eq_single a]
                · simp [hind, hBa.1, h.1, eq_comm]
                · intro b _ hb; simp [hind, hb]
                · simp
              have hiI : ∀ v, M.incomingGainMass A ind v = if v = M.head a then M.gain a else 0 := by
                intro v
                simp only [M2VPI.incomingGainMass]
                rw [Finset.sum_eq_single a]
                · simp [hind, hBa.1, eq_comm]
                · intro b _ hb; simp [hind, hb]
                · simp
              have hcI : M.flowCost A ind = M.cost a := by
                simp only [M2VPI.flowCost]
                rw [Finset.sum_eq_single a]
                · simp [hind, hBa.1]
                · intro b _ hb; simp [hind, hb]
                · simp
              refine ⟨fun e => 1 * ind e + M.gain a * x' e + 0 * ind e + 0 * ind e, ?_, ?_, ?_, ?_⟩
              · intro e
                have : 0 ≤ ind e := by simp only [hind]; split_ifs <;> norm_num
                have := hx'0 e
                have := M.gain_pos a
                positivity
              · rw [hlinO, hoI, hx'o]
                have : u ≠ s := by rw [← h.1]; exact fun h' => hBa.2 h'.symm
                simp [this]
              · intro v
                rw [hnet, hlinO, hlinI, hoI, hiI]
                have := hx'n v
                rw [hnet] at this
                simp only [M2VPI.Walk.gain]
                split_ifs at this ⊢ <;> linear_combination M.gain a * this
              · rw [hlinC, hcI, hx'c]; simp [M2VPI.Walk.cost]
          have hG : ∀ x0 : Fin m → ℝ, M.InD A u x0 → ∀ (a b c : ℝ) (x y z : Fin m → ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c →
              (∀ e, 0 ≤ x e) → (∀ e, 0 ≤ y e) → (∀ e, 0 ≤ z e) →
              M.outgoingMass A x u = 0 → M.outgoingMass A y u = 0 → M.outgoingMass A z u = 0 →
              (∀ v, v ≠ u → a * M.netFlow A x v + b * M.netFlow A y v + c * M.netFlow A z v = 0) →
              a * M.flowCost A x + b * M.flowCost A y + c * M.flowCost A z
                - δ * (a * M.netFlow A x u + b * M.netFlow A y u + c * M.netFlow A z u) < 0 →
              M.paramF A u δ = ⊥ := by
            intro x0 hx0 a b c x y z ha hb hc hx hy hz hox hoy hoz hnv hρ
            obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = a * M.flowCost A x + b * M.flowCost A y + c * M.flowCost A z
                - δ * (a * M.netFlow A x u + b * M.netFlow A y u + c * M.netFlow A z u) := ⟨_, rfl⟩
            rw [← hρd] at hρ
            have key : ∀ r : ℝ, ∃ p, M.InD A u p ∧ M.flowCost A p - δ * M.denominator A u p < r := by
              intro r
              obtain ⟨F0, hF0⟩ : ∃ F0, F0 = M.flowCost A x0 - δ * M.denominator A u x0 := ⟨_, rfl⟩
              obtain ⟨t, ht⟩ : ∃ t, t = (|F0| + |r| + 1) / (-ρ) := ⟨_, rfl⟩
              have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by positivity) (by linarith)
              have htρ : t * ρ = -(|F0| + |r| + 1) := by
                have hρ0 : ρ ≠ 0 := ne_of_lt hρ
                rw [ht]; field_simp
              refine ⟨fun e => 1 * x0 e + (t*a) * x e + (t*b) * y e + (t*c) * z e, ⟨?_, ?_, ?_⟩, ?_⟩
              · intro e
                have := hx0.1 e; have := hx e; have := hy e; have := hz e
                positivity
              · rw [hlinO, hx0.2.1, hox, hoy, hoz]; ring
              · intro v hv
                have h1 := hx0.2.2 v hv
                have h2 := hnv v hv
                rw [hnet] at h1 h2 ⊢
                rw [hnet, hnet] at h2
                rw [hlinO, hlinI]
                linear_combination h1 + t * h2
              · have hFp : M.flowCost A (fun e => 1 * x0 e + (t*a) * x e + (t*b) * y e + (t*c) * z e)
                    - δ * M.denominator A u (fun e => 1 * x0 e + (t*a) * x e + (t*b) * y e + (t*c) * z e)
                    = F0 + t * ρ := by
                  simp only [M2VPI.denominator] at hF0 ⊢
                  rw [hlinC, hlinI, hF0, hρd, hnet x u, hnet y u, hnet z u, hox, hoy, hoz]; ring
                rw [hFp, htρ]
                have := le_abs_self F0; have := neg_abs_le r; linarith
            rw [M2VPI.paramF, sInf_eq_bot]
            intro b hb
            induction b using EReal.rec with
            | bot => exact absurd hb (lt_irrefl _)
            | coe r =>
              obtain ⟨p, hp, hpr⟩ := key r
              exact ⟨_, ⟨p, hp, rfl⟩, EReal.coe_lt_coe_iff.2 hpr⟩
            | top =>
              obtain ⟨p, hp, hpr⟩ := key 0
              exact ⟨_, ⟨p, hp, rfl⟩, EReal.coe_lt_top _⟩
          constructor
          swap
          · rintro ⟨⟨x0, hx0⟩, hcase⟩
            dsimp only at hcase
            rcases hcase with ⟨w, C, hC, hCB, hCneg⟩ |
              ⟨u1, v1, C, D, P, hC, hD, hPs, hPf, hPpath, hCB, hDB, hPB, hCgen, hDabs, hineq⟩ |
              ⟨v1, C, P, hC, hPs, hPf, hPpath, hCB, hPB, hCgen, hineq⟩
            · obtain ⟨hs, hf, -, -⟩ := hC
              have hv := C.valid
              rw [hs, hf] at hv
              obtain ⟨xC, hxC0, hxCo, hxCn, hxCc⟩ := hW C.edges w w hv hCB
              have hg1 : M2VPI.Walk.gain M C.edges = 1 := hCneg.1
              have hc1 : M2VPI.Walk.cost M C.edges < 0 := hCneg.2
              refine hG x0 hx0 1 0 0 xC xC xC (by norm_num) le_rfl le_rfl hxC0 hxC0 hxC0 hxCo hxCo hxCo ?_ ?_
              · intro v _; simp [hxCn, hg1]
              · simp [hxCn, hg1, hxCc, hc1]
            · obtain ⟨hCs, hCf, -, -⟩ := hC
              obtain ⟨hDs, hDf, -, -⟩ := hD
              have hvC := C.valid; rw [hCs, hCf] at hvC
              have hvD := D.valid; rw [hDs, hDf] at hvD
              have hvP := P.valid; rw [hPs, hPf] at hvP
              obtain ⟨xC, hxC0, hxCo, hxCn, hxCc⟩ := hW C.edges u1 u1 hvC hCB
              obtain ⟨xD, hxD0, hxDo, hxDn, hxDc⟩ := hW D.edges v1 v1 hvD hDB
              obtain ⟨xP, hxP0, hxPo, hxPn, hxPc⟩ := hW P.edges u1 v1 hvP hPB
              simp only [M2VPI.Walk.FlowGenerating, M2VPI.Walk.FlowAbsorbing, M2VPI.Walk.walkCost,
                M2VPI.Walk.walkGain] at hCgen hDabs hineq
              have hgP := hgpos P.edges
              have hC1 : M2VPI.Walk.gain M C.edges - 1 ≠ 0 := by linarith
              have hD1 : 1 - M2VPI.Walk.gain M D.edges ≠ 0 := by linarith
              have hnetall : ∀ v, 1 / (M2VPI.Walk.gain M C.edges - 1) * M.netFlow A xC v
                  + 1 * M.netFlow A xP v
                  + M2VPI.Walk.gain M P.edges / (1 - M2VPI.Walk.gain M D.edges) * M.netFlow A xD v = 0 := by
                intro v
                rw [hxCn, hxPn, hxDn]
                split_ifs <;> field_simp <;> ring
              refine hG x0 hx0 _ 1 _ xC xP xD (by apply div_nonneg <;> linarith) (by norm_num)
                (by apply div_nonneg <;> linarith) hxC0 hxP0 hxD0 hxCo hxPo hxDo (fun v _ => hnetall v) ?_
              rw [hnetall u, hxCc, hxPc, hxDc]
              have e1 : 1 / (M2VPI.Walk.gain M C.edges - 1) * M2VPI.Walk.cost M C.edges
                  = -(-M2VPI.Walk.cost M C.edges / (M2VPI.Walk.gain M C.edges - 1)) := by ring
              have e2 : M2VPI.Walk.gain M P.edges / (1 - M2VPI.Walk.gain M D.edges) * M2VPI.Walk.cost M D.edges
                  = M2VPI.Walk.gain M P.edges * (M2VPI.Walk.cost M D.edges / (1 - M2VPI.Walk.gain M D.edges)) := by
                ring
              rw [e1, e2]; linarith
            · obtain ⟨hCs, hCf, -, -⟩ := hC
              have hvC := C.valid; rw [hCs, hCf] at hvC
              have hvP := P.valid; rw [hPs, hPf] at hvP
              obtain ⟨xC, hxC0, hxCo, hxCn, hxCc⟩ := hW C.edges v1 v1 hvC hCB
              obtain ⟨xP, hxP0, hxPo, hxPn, hxPc⟩ := hW P.edges v1 u hvP hPB
              simp only [M2VPI.Walk.FlowGenerating, M2VPI.Walk.walkCost,
                M2VPI.Walk.walkGain] at hCgen hineq
              have hnetall : ∀ v, 1 * M.netFlow A xC v
                  + (M2VPI.Walk.gain M C.edges - 1) * M.netFlow A xP v + 0 * M.netFlow A xC v
                  = -((M2VPI.Walk.gain M C.edges - 1) * M2VPI.Walk.gain M P.edges) * (if v = u then 1 else 0) := by
                intro v
                rw [hxCn, hxPn]
                split_ifs <;> ring
              refine hG x0 hx0 1 (M2VPI.Walk.gain M C.edges - 1) 0 xC xP xC (by norm_num) (by linarith) le_rfl
                hxC0 hxP0 hxC0 hxCo hxPo hxCo (fun v hv => by rw [hnetall v]; simp [hv]) ?_
              rw [hnetall u, hxCc, hxPc]
              simp only [if_true]
              linarith
          · intro hbot
            have hne : ∃ x, M.InD A u x := by
              by_contra hcon
              push_neg at hcon
              have : {z : EReal | ∃ x, M.InD A u x ∧
                  z = ((M.flowCost A x - δ * M.denominator A u x : ℝ) : EReal)} = ∅ := by
                ext z; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
                rintro ⟨x, hx, -⟩; exact hcon x hx
              rw [M2VPI.paramF, this, sInf_empty] at hbot
              exact top_ne_bot hbot
            refine ⟨hne, ?_⟩
            dsimp only
            by_contra hno
            simp only [not_or] at hno
            obtain ⟨hnU, hnBi, hnG⟩ := hno
            suffices hlow : ∃ L : ℝ, ∀ x, M.InD A u x → L ≤ M.flowCost A x - δ * M.denominator A u x by
              obtain ⟨L, hL⟩ := hlow
              have : ((L : ℝ) : EReal) ≤ M.paramF A u δ := by
                rw [M2VPI.paramF]; apply le_sInf; rintro z ⟨x, hx, rfl⟩
                exact EReal.coe_le_coe_iff.2 (hL x hx)
              rw [hbot] at this; exact EReal.coe_ne_bot _ (le_bot_iff.1 this)
            obtain ⟨S, hS⟩ : ∃ S : Set (List (Fin m)), S = {l | l.length ≤ n} := ⟨_, rfl⟩
            have hSfin : S.Finite := by rw [hS]; exact List.finite_length_le _ _
            obtain ⟨K, hK⟩ : BddAbove ((fun p : List (Fin m) × List (Fin m) =>
                (-M2VPI.Walk.cost M p.1 / (M2VPI.Walk.gain M p.1 - 1) - M2VPI.Walk.cost M p.2)
                  / M2VPI.Walk.gain M p.2) '' (S ×ˢ S)) :=
              ((hSfin.prod hSfin).image _).bddAbove
            obtain ⟨Term, hTerm⟩ : ∃ Term : Fin n → Set ℝ, Term = fun w => {r | r = K ∨ (w = u ∧ r = δ) ∨
                ∃ l : List (Fin m), M.IsWalkEdges w w l ∧ l ≠ [] ∧
                  (M2VPI.Walk.verticesFrom M w l).dropLast.Nodup ∧ (∀ e ∈ l, A e ∧ M.tail e ≠ u) ∧
                  M2VPI.Walk.gain M l < 1 ∧ r = M2VPI.Walk.cost M l / (1 - M2VPI.Walk.gain M l)} := ⟨_, rfl⟩
            have hTermMem : ∀ w r, r ∈ Term w ↔ (r = K ∨ (w = u ∧ r = δ) ∨
                ∃ l : List (Fin m), M.IsWalkEdges w w l ∧ l ≠ [] ∧
                  (M2VPI.Walk.verticesFrom M w l).dropLast.Nodup ∧ (∀ e ∈ l, A e ∧ M.tail e ≠ u) ∧
                  M2VPI.Walk.gain M l < 1 ∧ r = M2VPI.Walk.cost M l / (1 - M2VPI.Walk.gain M l)) := by
              intro w r; rw [hTerm]; rfl
            obtain ⟨TA, hTA⟩ : ∃ TA : Set ℝ, TA = {K, δ} ∪
                (fun l => M2VPI.Walk.cost M l / (1 - M2VPI.Walk.gain M l)) '' S := ⟨_, rfl⟩
            have hTAfin : TA.Finite := by
              rw [hTA]; exact (Set.toFinite _).union (hSfin.image _)
            have hTsub : ∀ w T, T ∈ Term w → T ∈ TA := by
              intro w T hT
              rw [hTA]
              rcases (hTermMem w T).1 hT with h | ⟨_, h⟩ | ⟨l, _, _, hnd, _, _, h⟩
              · left; simp [h]
              · left; simp [h]
              · right; refine ⟨l, ?_, h.symm⟩; rw [hS]; exact hclen l w hnd
            obtain ⟨Opt, hOpt⟩ : ∃ Opt : Fin n → Set ℝ, Opt = fun v => {r | ∃ (w : Fin n) (l : List (Fin m)) (T : ℝ),
                M.IsWalkEdges v w l ∧ (M2VPI.Walk.verticesFrom M v l).Nodup ∧ (∀ e ∈ l, A e ∧ M.tail e ≠ u) ∧
                T ∈ Term w ∧ r = M2VPI.Walk.cost M l + M2VPI.Walk.gain M l * T} := ⟨_, rfl⟩
            have hOptMem : ∀ v r, r ∈ Opt v ↔ ∃ (w : Fin n) (l : List (Fin m)) (T : ℝ),
                M.IsWalkEdges v w l ∧ (M2VPI.Walk.verticesFrom M v l).Nodup ∧ (∀ e ∈ l, A e ∧ M.tail e ≠ u) ∧
                T ∈ Term w ∧ r = M2VPI.Walk.cost M l + M2VPI.Walk.gain M l * T := by
              intro v r; rw [hOpt]; rfl
            have hOptfin : ∀ v, (Opt v).Finite := by
              intro v
              refine ((hSfin.prod hTAfin).image
                (fun p : List (Fin m) × ℝ => M2VPI.Walk.cost M p.1 + M2VPI.Walk.gain M p.1 * p.2)).subset ?_
              intro r hr
              obtain ⟨w, l, T, _, hnd, _, hT, rfl⟩ := (hOptMem v r).1 hr
              refine ⟨(l, T), ⟨?_, hTsub w T hT⟩, rfl⟩
              show l ∈ S
              rw [hS]; exact hplen l v hnd
            have hOptne : ∀ v, (Opt v).Nonempty := by
              intro v
              refine ⟨_, (hOptMem v _).2 ⟨v, [], K, rfl, by simp [M2VPI.Walk.verticesFrom], by simp,
                (hTermMem v K).2 (Or.inl rfl), rfl⟩⟩
            obtain ⟨U, hU⟩ : ∃ U : Fin n → ℝ, U = fun v => sInf (Opt v) := ⟨_, rfl⟩
            have hUle : ∀ v r, r ∈ Opt v → U v ≤ r := by
              intro v r hr; rw [hU]; exact csInf_le (hOptfin v).bddBelow hr
            have htriv : ∀ v T, T ∈ Term v → T ∈ Opt v := by
              intro v T hT
              exact (hOptMem v T).2 ⟨v, [], T, rfl, by simp [M2VPI.Walk.verticesFrom], by simp, hT,
                by simp [M2VPI.Walk.cost, M2VPI.Walk.gain]⟩
            have hmain : ∀ e, A e → M.tail e ≠ u → ∀ r ∈ Opt (M.head e),
                U (M.tail e) ≤ M.cost e + M.gain e * r := by
              intro e hAe hte r hr
              obtain ⟨w, l, T, hwalk, hnd, hlB, hT, rfl⟩ := (hOptMem _ _).1 hr
              by_cases hin : M.tail e ∈ M2VPI.Walk.verticesFrom M (M.head e) l
              · obtain ⟨l1, l2, rfl, h1, h2⟩ := hsplit l _ _ _ hwalk hin
                rw [hvApp l1 l2 _ _ h1] at hnd
                have hnd2 : (M2VPI.Walk.verticesFrom M (M.tail e) l2).Nodup :=
                  hnd.sublist (List.sublist_append_right _ _)
                have hnd1 : (M2VPI.Walk.verticesFrom M (M.head e) l1).dropLast.Nodup :=
                  hnd.sublist (List.sublist_append_left _ _)
                have htmem : M.tail e ∈ M2VPI.Walk.verticesFrom M (M.tail e) l2 := by
                  cases l2 <;> simp [M2VPI.Walk.verticesFrom]
                have hdisj : M.tail e ∉ (M2VPI.Walk.verticesFrom M (M.head e) l1).dropLast := by
                  intro hmem
                  exact (List.disjoint_of_nodup_append hnd) hmem htmem
                have hCwalk : M.IsWalkEdges (M.tail e) (M.tail e) (e :: l1) := ⟨rfl, h1⟩
                have hCnd : (M2VPI.Walk.verticesFrom M (M.tail e) (e :: l1)).dropLast.Nodup := by
                  simp only [M2VPI.Walk.verticesFrom]
                  rw [List.dropLast_cons_of_ne_nil (hvne _ _)]
                  exact List.nodup_cons.2 ⟨hdisj, hnd1⟩
                have hCB : ∀ e' ∈ e :: l1, A e' ∧ M.tail e' ≠ u := by
                  intro e' he'
                  rcases List.mem_cons.1 he' with h | h
                  · subst h; exact ⟨hAe, hte⟩
                  · exact hlB e' (List.mem_append_left _ h)
                have hl2B : ∀ e' ∈ l2, A e' ∧ M.tail e' ≠ u := fun e' h => hlB e' (List.mem_append_right _ h)
                have hV2 : U (M.tail e) ≤ M2VPI.Walk.cost M l2 + M2VPI.Walk.gain M l2 * T :=
                  hUle _ _ ((hOptMem _ _).2 ⟨w, l2, T, h2, hnd2, hl2B, hT, rfl⟩)
                have hval : M.cost e + M.gain e * (M2VPI.Walk.cost M (l1 ++ l2) + M2VPI.Walk.gain M (l1 ++ l2) * T)
                    = M2VPI.Walk.cost M (e :: l1) + M2VPI.Walk.gain M (e :: l1) *
                      (M2VPI.Walk.cost M l2 + M2VPI.Walk.gain M l2 * T) := by
                  rw [hcostApp, hgainApp]; simp only [M2VPI.Walk.cost, M2VPI.Walk.gain]; ring
                rw [hval]
                have hgCpos := hgpos (e :: l1)
                rcases lt_trichotomy (M2VPI.Walk.gain M (e :: l1)) 1 with hlt | heq | hgt
                · have hUc : U (M.tail e) ≤ M2VPI.Walk.cost M (e :: l1) / (1 - M2VPI.Walk.gain M (e :: l1)) :=
                    hUle _ _ (htriv _ _ ((hTermMem _ _).2 (Or.inr (Or.inr
                      ⟨e :: l1, hCwalk, List.cons_ne_nil _ _, hCnd, hCB, hlt, rfl⟩))))
                  have h3 : U (M.tail e) * (1 - M2VPI.Walk.gain M (e :: l1)) ≤ M2VPI.Walk.cost M (e :: l1) :=
                    (le_div_iff₀ (by linarith)).1 hUc
                  have h4 : M2VPI.Walk.gain M (e :: l1) * U (M.tail e) ≤ M2VPI.Walk.gain M (e :: l1) *
                      (M2VPI.Walk.cost M l2 + M2VPI.Walk.gain M l2 * T) :=
                    mul_le_mul_of_nonneg_left hV2 (le_of_lt hgCpos)
                  linarith
                · have h0 : 0 ≤ M2VPI.Walk.cost M (e :: l1) := by
                    by_contra hneg
                    push_neg at hneg
                    exact hnU ⟨M.tail e, ⟨M.tail e, M.tail e, e :: l1, hCwalk⟩,
                      ⟨rfl, rfl, List.cons_ne_nil _ _, hCnd⟩, hCB, heq, hneg⟩
                  rw [heq]; linarith
                · have hg1 : 0 < M2VPI.Walk.gain M (e :: l1) - 1 := by linarith
                  have hkey : -M2VPI.Walk.cost M (e :: l1) ≤ (M2VPI.Walk.gain M (e :: l1) - 1) *
                      (M2VPI.Walk.cost M l2 + M2VPI.Walk.gain M l2 * T) := by
                    rcases (hTermMem w T).1 hT with hTK | ⟨hwu, hTδ⟩ | ⟨lD, hDw, hDne, hDnd, hDB, hDlt, hTD⟩
                    · have hθ := hK ⟨(e :: l1, l2), ⟨by rw [hS]; exact hclen _ _ hCnd,
                        by rw [hS]; exact hplen _ _ hnd2⟩, rfl⟩
                      simp only at hθ
                      have h5 := (div_le_iff₀ (hgpos l2)).1 hθ
                      have h6 : -M2VPI.Walk.cost M (e :: l1) / (M2VPI.Walk.gain M (e :: l1) - 1) ≤
                          M2VPI.Walk.cost M l2 + M2VPI.Walk.gain M l2 * T := by
                        rw [hTK]; linarith
                      rw [div_le_iff₀ hg1] at h6
                      linarith
                    · by_contra hlt
                      push_neg at hlt
                      rw [hwu] at h2
                      apply hnG
                      refine ⟨M.tail e, ⟨M.tail e, M.tail e, e :: l1, hCwalk⟩, ⟨M.tail e, u, l2, h2⟩,
                        ⟨rfl, rfl, List.cons_ne_nil _ _, hCnd⟩, rfl, rfl, hnd2, hCB, hl2B, hgt, ?_⟩
                      show M2VPI.Walk.cost M (e :: l1) + (M2VPI.Walk.gain M (e :: l1) - 1) *
                        (M2VPI.Walk.cost M l2 + M2VPI.Walk.gain M l2 * δ) < 0
                      rw [← hTδ]; linarith
                    · by_contra hlt
                      push_neg at hlt
                      apply hnBi
                      refine ⟨M.tail e, w, ⟨M.tail e, M.tail e, e :: l1, hCwalk⟩, ⟨w, w, lD, hDw⟩,
                        ⟨M.tail e, w, l2, h2⟩, ⟨rfl, rfl, List.cons_ne_nil _ _, hCnd⟩, ⟨rfl, rfl, hDne, hDnd⟩,
                        rfl, rfl, hnd2, hCB, hDB, hl2B, hgt, hDlt, ?_⟩
                      show M2VPI.Walk.cost M l2 + M2VPI.Walk.gain M l2 *
                        (M2VPI.Walk.cost M lD / (1 - M2VPI.Walk.gain M lD)) <
                        -M2VPI.Walk.cost M (e :: l1) / (M2VPI.Walk.gain M (e :: l1) - 1)
                      rw [← hTD, lt_div_iff₀ hg1]; linarith
                  linarith
              · apply hUle
                refine (hOptMem _ _).2 ⟨w, e :: l, T, ⟨rfl, hwalk⟩, ?_, ?_, hT, ?_⟩
                · simp only [M2VPI.Walk.verticesFrom]; exact List.nodup_cons.2 ⟨hin, hnd⟩
                · intro e' he'
                  rcases List.mem_cons.1 he' with h | h
                  · subst h; exact ⟨hAe, hte⟩
                  · exact hlB e' h
                · simp only [M2VPI.Walk.cost, M2VPI.Walk.gain]; ring
            obtain ⟨yh, hyh⟩ : ∃ yh : Fin n → ℝ, yh = fun v => if v = u then δ else U v := ⟨_, rfl⟩
            have hdualB : ∀ e, A e → M.tail e ≠ u → U (M.tail e) ≤ M.cost e + M.gain e * yh (M.head e) := by
              intro e hA ht
              by_cases hh : M.head e = u
              · have hy : yh (M.head e) = δ := by simp [hyh, hh]
                rw [hy]
                apply hmain e hA ht
                rw [hh]
                exact htriv _ _ ((hTermMem u δ).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
              · have hy : yh (M.head e) = U (M.head e) := by simp [hyh, hh]
                rw [hy]
                have hge := M.gain_pos e
                have : (U (M.tail e) - M.cost e) / M.gain e ≤ U (M.head e) := by
                  have hUh : U (M.head e) = sInf (Opt (M.head e)) := by rw [hU]
                  rw [hUh]
                  apply le_csInf (hOptne _)
                  intro r hr
                  rw [div_le_iff₀' hge]
                  have := hmain e hA ht r hr
                  linarith
                rw [div_le_iff₀' hge] at this
                linarith
            obtain ⟨Y0, hY0⟩ : ∃ Y0 : ℝ, Y0 = -∑ e, (|M.cost e| + M.gain e * |yh (M.head e)|) := ⟨_, rfl⟩
            obtain ⟨yo, hyo⟩ : ∃ yo : Fin n → ℝ, yo = fun v => if v = u then Y0 else U v := ⟨_, rfl⟩
            have hdual : ∀ e, A e → yo (M.tail e) - M.gain e * yh (M.head e) ≤ M.cost e := by
              intro e hA
              by_cases ht : M.tail e = u
              · have hy : yo (M.tail e) = Y0 := by simp [hyo, ht]
                rw [hy]
                have hs : |M.cost e| + M.gain e * |yh (M.head e)| ≤
                    ∑ e, (|M.cost e| + M.gain e * |yh (M.head e)|) :=
                  Finset.single_le_sum (f := fun e => |M.cost e| + M.gain e * |yh (M.head e)|)
                    (fun i _ => add_nonneg (abs_nonneg _) (mul_nonneg (le_of_lt (M.gain_pos i)) (abs_nonneg _)))
                    (Finset.mem_univ e)
                have h1 := neg_abs_le (M.cost e)
                have h2 : M.gain e * (-|yh (M.head e)|) ≤ M.gain e * yh (M.head e) :=
                  mul_le_mul_of_nonneg_left (neg_abs_le _) (le_of_lt (M.gain_pos e))
                linarith
              · have hy : yo (M.tail e) = U (M.tail e) := by simp [hyo, ht]
                rw [hy]
                have := hdualB e hA ht
                linarith
            refine ⟨Y0 - δ, fun x hx => ?_⟩
            have hsumO : ∑ v, yo v * M.outgoingMass A x v = ∑ e, (if A e then x e * yo (M.tail e) else 0) := by
              simp only [M2VPI.outgoingMass, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun e _ => ?_)
              by_cases hA : A e
              · rw [Finset.sum_eq_single (M.tail e)]
                · simp [hA, mul_comm]
                · intro b _ hb; simp [Ne.symm hb]
                · simp
              · simp [hA]
            have hsumI : ∑ v, yh v * M.incomingGainMass A x v =
                ∑ e, (if A e then yh (M.head e) * (M.gain e * x e) else 0) := by
              simp only [M2VPI.incomingGainMass, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun e _ => ?_)
              by_cases hA : A e
              · rw [Finset.sum_eq_single (M.head e)]
                · simp [hA]
                · intro b _ hb; simp [Ne.symm hb]
                · simp
              · simp [hA]
            have hcmp : ∑ e, ((if A e then x e * yo (M.tail e) else 0) -
                (if A e then yh (M.head e) * (M.gain e * x e) else 0)) ≤ M.flowCost A x := by
              simp only [M2VPI.flowCost]
              refine Finset.sum_le_sum (fun e _ => ?_)
              by_cases hA : A e
              · simp only [hA, if_true]
                have := mul_le_mul_of_nonneg_left (hdual e hA) (hx.1 e)
                nlinarith
              · simp [hA]
            rw [Finset.sum_sub_distrib, ← hsumO, ← hsumI, ← Finset.sum_sub_distrib,
              Finset.sum_eq_single u] at hcmp
            · have hyou : yo u = Y0 := by simp [hyo]
              have hyhu : yh u = δ := by simp [hyh]
              rw [hyou, hyhu, hx.2.1] at hcmp
              simp only [M2VPI.denominator]
              linarith
            · intro v _ hv
              have h1 : yo v = U v := by simp [hyo, hv]
              have h2 : yh v = U v := by simp [hyh, hv]
              have h3 := hx.2.2 v hv
              rw [hnet] at h3
              rw [h1, h2]
              linear_combination U v * h3
            · simp
