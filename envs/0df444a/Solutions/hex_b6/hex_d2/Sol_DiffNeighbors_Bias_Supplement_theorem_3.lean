-- Prove2me | solution 1 for DiffNeighbors.Bias.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:33:31.525846+00:00
-- url     : https://prove2.me/submissions/c9c930ef-aa96-4927-bd05-039bf98ddca0

import Mathlib
import Definitions.hex_00.hex_d8.Def_DiffNeighbors_Bias_Supplement_SmoothModel
import Definitions.hex_0d.hex_1b.Def_DiffNeighbors_Bias_Supplement_ClusterModel

open DiffNeighbors
open DiffNeighbors.Bias
open DiffNeighbors.Bias.Supplement

/-- Theorem 3, p. 13; Appendix A.2, pp. 28-29 supplies the explicit constant L.
Cluster assignments, not unit assignments, are independent Bernoulli(p).
The own cluster is excluded as stipulated on p. 28. Nonnegative L is explicit:
without it a degree-one graph has a vacuous Assumption 2 and negative RHS. -/
theorem solution {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (c : ι → κ)
    (f : ι → (ι → Bool) → ℝ) (g : ι → Bool → (ι → ℝ) → ℝ)
    (p δ L : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hNI : NeighborhoodInterference G f) (hg : SmoothInterference G f g δ L) :
    |ate f - bernExp p (dnCluster G c p f)| ≤
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ i, (outsideDegree G c i : ℝ) ^ 2 * L * δ ^ 2 := by
          classical
          obtain ⟨hg1, hg2, hg3, hg4⟩ := hg
          have AN : ∀ (S : Set (ι → ℝ)) (h : (ι → ℝ) → ℝ), DifferentiableOn ℝ h S →
            DifferentiableOn ℝ (fderivWithin ℝ h S) S → ∀ (y u v : ι → ℝ) (M : ℝ),
            (∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, y + s • u + t • v ∈ S) →
            (∀ x ∈ S, |fderivWithin ℝ (fderivWithin ℝ h S) S x v u| ≤ M) →
            |h (y + u + v) - h (y + u) - h (y + v) + h y| ≤ M := by
            intro S
            open Set in
              intro h h1 h2 y u v M hbox hM
              have hχ : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
                  HasDerivWithinAt (fun t : ℝ => fderivWithin ℝ h S (y + s • u + t • v) u)
                    (fderivWithin ℝ (fderivWithin ℝ h S) S (y + s • u + t • v) v u) (Icc 0 1) t := by
                intro s hs t ht
                have hl : HasDerivAt (fun t : ℝ => y + s • u + t • v) v t := by
                  simpa using ((hasDerivAt_id t).smul_const v).const_add (y + s • u)
                have hD := (h2 _ (hbox s hs t ht)).hasFDerivWithinAt
                have hc := hD.comp_hasDerivWithinAt t hl.hasDerivWithinAt (fun t' ht' => hbox s hs t' ht')
                exact (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivWithinAt t hc
              have hψ' : ∀ s ∈ Icc (0:ℝ) 1,
                  ‖fderivWithin ℝ h S (y + s • u + v) u - fderivWithin ℝ h S (y + s • u) u‖ ≤ M := by
                intro s hs
                have := norm_image_sub_le_of_norm_deriv_le_segment'
                  (f := fun t : ℝ => fderivWithin ℝ h S (y + s • u + t • v) u) (hχ s hs)
                  (fun t ht => by rw [Real.norm_eq_abs]; exact hM _ (hbox s hs t (Ico_subset_Icc_self ht))) 1 (by simp)
                simpa using this
              have hψ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun s : ℝ => h (y + s • u + v) - h (y + s • u))
                  (fderivWithin ℝ h S (y + s • u + v) u - fderivWithin ℝ h S (y + s • u) u) (Icc 0 1) s := by
                intro s hs
                have hl1 : HasDerivAt (fun s : ℝ => y + s • u + v) u s := by
                  simpa using (((hasDerivAt_id s).smul_const u).const_add y).add_const v
                have hl2 : HasDerivAt (fun s : ℝ => y + s • u) u s := by
                  simpa using (((hasDerivAt_id s).smul_const u).const_add y)
                have m1 : ∀ s ∈ Icc (0:ℝ) 1, y + s • u + v ∈ S := fun s hs => by
                  simpa using hbox s hs 1 (by simp)
                have m2 : ∀ s ∈ Icc (0:ℝ) 1, y + s • u ∈ S := fun s hs => by
                  simpa using hbox s hs 0 (by simp)
                have e1 := (h1 _ (m1 s hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s hl1.hasDerivWithinAt
                  (fun s' hs' => m1 s' hs')
                have e2 := (h1 _ (m2 s hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s hl2.hasDerivWithinAt
                  (fun s' hs' => m2 s' hs')
                exact e1.sub e2
              have := norm_image_sub_le_of_norm_deriv_le_segment' hψ
                (fun s hs => hψ' s (Ico_subset_Icc_self hs)) 1 (by simp)
              simp only [Real.norm_eq_abs, one_smul, zero_smul, add_zero, sub_zero, mul_one] at this
              convert this using 2; ring
          set w : (κ → Bool) → ℝ := fun z => ∏ D, if z D then p else 1 - p with hw
          have hwnn : ∀ z, 0 ≤ w z := fun z => Finset.prod_nonneg (fun D _ => by split_ifs <;> linarith)
          have hwsum : ∑ z, w z = 1 := by
            have := (Finset.prod_univ_sum (fun _ : κ => (Finset.univ : Finset Bool))
              (fun _ b => if b then p else 1 - p)).symm
            rw [Fintype.piFinset_univ] at this
            simp only [hw]; rw [this]; simp
          have hEabs : ∀ (h : (κ → Bool) → ℝ) (M : ℝ), (∀ z, |h z| ≤ M) → |∑ z, w z * h z| ≤ M := by
            intro h M hM
            calc |∑ z, w z * h z| ≤ ∑ z, |w z * h z| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ z, w z * |h z| := by
                  refine Finset.sum_congr rfl (fun z _ => ?_); rw [abs_mul, abs_of_nonneg (hwnn z)]
              _ ≤ ∑ z, w z * M := Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hM z) (hwnn z))
              _ = M := by rw [← Finset.sum_mul, hwsum, one_mul]
          have hEconst : ∀ a : ℝ, ∑ z, w z * a = a := fun a => by rw [← Finset.sum_mul, hwsum, one_mul]
          have L1 : ∀ (h : (κ → Bool) → ℝ) (C : κ), ∑ z, w z * h z =
              ∑ z, w z * (p * h (Function.update z C true) + (1 - p) * h (Function.update z C false)) := by
            intro h C
            set r : (κ → Bool) → ℝ := fun z => ∏ D ∈ Finset.univ.erase C, if z D then p else 1 - p with hr
            have hwu : ∀ z b, w (Function.update z C b) = (if b then p else 1 - p) * r z := by
              intro z b
              simp only [hw, hr]
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ C)]
              simp only [Function.update_self]
              congr 1
              refine Finset.prod_congr rfl (fun D hD => ?_)
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hD)]
            set σ : (κ → Bool) → (κ → Bool) := fun z => Function.update z C (!z C) with hσ
            have hinv : Function.Involutive σ := by
              intro z; simp only [hσ, Function.update_self, Bool.not_not, Function.update_idem,
                Function.update_eq_self]
            have hsig : ∀ H : (κ → Bool) → ℝ, ∑ z, H (σ z) = ∑ z, H z := fun H =>
              Equiv.sum_comp (Function.Involutive.toPerm σ hinv) H
            set F : (κ → Bool) → ℝ := fun z => w z * h z with hF
            set R : (κ → Bool) → ℝ := fun z => w z * (p * h (Function.update z C true) +
              (1 - p) * h (Function.update z C false)) with hR
            have pt : ∀ z0, F (Function.update z0 C true) + F (Function.update z0 C false) =
                R (Function.update z0 C true) + R (Function.update z0 C false) := by
              intro z0
              simp only [hF, hR, hwu, Function.update_idem]
              simp; ring
            have pt2 : ∀ z, F z + F (σ z) = R z + R (σ z) := by
              intro z
              have e : z = Function.update z C (z C) := (Function.update_eq_self C z).symm
              simp only [hσ]
              rw [e]
              simp only [Function.update_self, Function.update_idem]
              cases z C
              · simp only [Bool.not_false]; rw [add_comm (F _), add_comm (R _)]; exact pt z
              · simp only [Bool.not_true]; exact pt z
            have := Finset.sum_congr rfl (fun z (_ : z ∈ Finset.univ) => pt2 z)
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsig F, hsig R] at this
            show ∑ z, F z = ∑ z, R z
            linarith

          have unit : ∀ i, |(f i (fun _ => true) - f i (fun _ => false)) - ∑ z, w z *
              ((eta p (unitTreatment c z) i + xi p (unitTreatment c z) i *
                ∑ C ∈ clusterNeighbors G c i, eta p z C) * f i (unitTreatment c z))| ≤
              (outsideDegree G c i : ℝ) ^ 2 * L * δ ^ 2 := by
            intro i
            set C0 := c i with hC0
            set N := clusterNeighbors G c i with hN
            have hC0N : C0 ∉ N := Finset.notMem_erase _ _
            have hNne : ∀ C ∈ N, C ≠ C0 := fun C hC h => hC0N (h ▸ hC)
            set dout := (outsideDegree G c i : ℝ) with hdout
            set n : κ → ℕ := fun C => (((G.neighborFinset i).filter (fun j => c j ≠ c i)).filter
              (fun j => c j = C)).card with hn
            have hsumn : ∑ C ∈ N, (n C : ℝ) = dout := by
              simp only [hn, hdout, outsideDegree]
              rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := N)]
              · push_cast; rfl
              · intro j hj
                simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe] at hj ⊢
                simp only [hN, clusterNeighbors, Finset.mem_erase, Finset.mem_image]
                exact ⟨hj.2, j, hj.1, rfl⟩
            have hdout0 : 0 ≤ dout := Nat.cast_nonneg _
            set φ : Bool → (κ → Bool) → ℝ := fun b z => f i (unitTreatment c (Function.update z C0 b)) with hφ
            set X : Bool → (κ → Bool) → (ι → ℝ) := fun b z' j =>
              δ * ind (decide (G.Adj i j) && Function.update z' C0 b (c j)) with hX
            have hφX : ∀ b z', φ b z' = g i b (X b z') := by
              intro b z'
              show _ = g i b (fun j => δ * ind ((fun j => (decide (G.Adj i j) && Function.update z' C0 b (c j))) j))
              rw [← hg1]
              unfold condOutcome
              apply hNI
              intro j hj
              rcases hj with rfl | hadj
              · simp [unitTreatment, hC0]
              · have hji : j ≠ i := (G.ne_of_adj hadj).symm
                simp [Function.update_of_ne hji, hadj, unitTreatment]
            have hXB : ∀ b z', X b z' ∈ interferenceBox δ := by
              intro b z'
              simp only [interferenceBox, Set.mem_Icc, Pi.le_def, hX]
              constructor <;> intro j <;> simp only [ind] <;> split_ifs <;> simp [hδ.le]
            set zS : Bool → Finset κ → (κ → Bool) → (κ → Bool) := fun b S z D => if D ∈ S then b else z D
              with hzS
            have PW : ∀ (b : Bool) (C : κ) (S : Finset κ) (z : κ → Bool), C ∈ N → S ⊆ N → C ∉ S →
                |φ b (Function.update (zS b S z) C true) - φ b (Function.update (zS b S z) C false)
                  - φ b (Function.update z C true) + φ b (Function.update z C false)|
                  ≤ (n C : ℝ) * dout * L * δ ^ 2 := by
              intro b C S z hCN hSN hCS
              have hCC0 : C ≠ C0 := hNne C hCN
              have hC0S : C0 ∉ S := fun h => hC0N (hSN h)
              set y := X b (Function.update z C false) with hy
              set u := X b (Function.update z C true) - y with hu
              set v := X b (Function.update (zS b S z) C false) - y with hv
              have e4 : X b (Function.update (zS b S z) C true) = y + u + v := by
                funext j
                simp only [hu, hv, hy, Pi.add_apply, Pi.sub_apply, hX]
                by_cases h0 : c j = C0
                · simp [Function.update_apply, h0, hCC0.symm]
                · by_cases hC : c j = C
                  · simp [Function.update_apply, hC, hCC0]
                  · by_cases hS : c j ∈ S
                    · simp [Function.update_apply, hzS, h0, hC, hS]
                    · simp [Function.update_apply, hzS, h0, hC, hS]
              have e1 : X b (Function.update z C true) = y + u := by simp [hu]
              have e2 : X b (Function.update (zS b S z) C false) = y + v := by simp [hv]
              have hy0 := hXB b (Function.update z C false)
              have hyu := hXB b (Function.update z C true)
              rw [e1] at hyu
              have hyv := hXB b (Function.update (zS b S z) C false)
              rw [e2] at hyv
              have hyuv := hXB b (Function.update (zS b S z) C true)
              rw [e4] at hyuv
              rw [hφX, hφX, hφX, hφX, e4, e1, e2]
              simp only [interferenceBox, Set.mem_Icc, Pi.le_def, Pi.add_apply, Pi.zero_apply] at hy0 hyu hyv hyuv
              have hbox : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
                  y + s • u + t • v ∈ interferenceBox δ := by
                intro s hs t ht
                simp only [interferenceBox, Set.mem_Icc, Pi.le_def, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul, Pi.zero_apply]
                obtain ⟨hs0, hs1⟩ := hs
                obtain ⟨ht0, ht1⟩ := ht
                have b1 : 0 ≤ (1-s)*(1-t) := mul_nonneg (by linarith) (by linarith)
                have b2 : 0 ≤ s*(1-t) := mul_nonneg (by linarith) (by linarith)
                have b3 : 0 ≤ (1-s)*t := mul_nonneg (by linarith) (by linarith)
                have b4 : 0 ≤ s*t := mul_nonneg (by linarith) (by linarith)
                refine ⟨fun j => ?_, fun j => ?_⟩
                · have hid : y j + s * u j + t * v j = (1-s)*(1-t)*y j + s*(1-t)*(y j+u j)
                      + (1-s)*t*(y j+v j) + s*t*(y j+u j+v j) := by ring
                  rw [hid]
                  nlinarith [mul_nonneg b1 (hy0.1 j), mul_nonneg b2 (hyu.1 j), mul_nonneg b3 (hyv.1 j),
                    mul_nonneg b4 (hyuv.1 j)]
                · have hid : δ - (y j + s * u j + t * v j) = (1-s)*(1-t)*(δ - y j) + s*(1-t)*(δ - (y j+u j))
                      + (1-s)*t*(δ - (y j+v j)) + s*t*(δ - (y j+u j+v j)) := by ring
                  have c1 := hy0.2 j
                  have c2 := hyu.2 j
                  have c3 := hyv.2 j
                  have c4 := hyuv.2 j
                  nlinarith [mul_nonneg b1 (sub_nonneg.mpr c1), mul_nonneg b2 (sub_nonneg.mpr c2),
                    mul_nonneg b3 (sub_nonneg.mpr c3), mul_nonneg b4 (sub_nonneg.mpr c4)]
              have hub : ∀ j, |u j| ≤ δ := fun j => by
                rw [abs_le]; constructor <;> linarith [hy0.1 j, hy0.2 j, hyu.1 j, hyu.2 j]
              have hvb : ∀ j, |v j| ≤ δ := fun j => by
                rw [abs_le]; constructor <;> linarith [hy0.1 j, hy0.2 j, hyv.1 j, hyv.2 j]
              set A := ((G.neighborFinset i).filter (fun j => c j ≠ c i)).filter (fun j => c j = C) with hA
              set Bs := ((G.neighborFinset i).filter (fun j => c j ≠ c i)).filter (fun j => c j ≠ C) with hBs
              have hu0 : ∀ k ∉ A, u k = 0 := by
                intro k hk
                simp only [hA, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hk
                simp only [hu, hy, Pi.sub_apply, hX]
                by_cases hadj : G.Adj i k
                · by_cases h0 : c k = C0
                  · simp [Function.update_apply, h0, hCC0.symm]
                  · have hC : c k ≠ C := fun h => hk ⟨⟨hadj, h0⟩, h⟩
                    simp [Function.update_apply, h0, hC]
                · simp [hadj]
              have hv0 : ∀ k ∉ Bs, v k = 0 := by
                intro k hk
                simp only [hBs, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hk
                simp only [hv, hy, Pi.sub_apply, hX]
                by_cases hadj : G.Adj i k
                · by_cases h0 : c k = C0
                  · simp [Function.update_apply, h0, hCC0.symm]
                  · have hC : c k = C := by
                      by_contra h; exact hk ⟨⟨hadj, h0⟩, h⟩
                    simp [Function.update_apply, hC]
                · simp [hadj]
              have expand : ∀ (x' : ι → ℝ) (A' : Finset ι), (∀ k ∉ A', x' k = 0) →
                  x' = ∑ j ∈ A', x' j • Pi.single j (1:ℝ) := by
                intro x' A' h0; funext k
                simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
                  mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq]
                split_ifs with hk
                · rfl
                · exact h0 k hk
              have hAcard : (A.card : ℝ) = n C := by simp only [hA, hn]
              have hBcard : (Bs.card : ℝ) ≤ dout := by
                simp only [hBs, hdout, outsideDegree]; exact_mod_cast Finset.card_filter_le _ _
              have hM : ∀ x ∈ interferenceBox δ, |fderivWithin ℝ (fderivWithin ℝ (g i b) (interferenceBox δ))
                  (interferenceBox δ) x v u| ≤ (n C : ℝ) * dout * L * δ ^ 2 := by
                intro x hx
                rw [expand v Bs hv0, expand u A hu0]
                simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul',
                  Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                calc _ ≤ ∑ j ∈ A, δ * ∑ k ∈ Bs, δ * L := by
                      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
                      rw [abs_mul]
                      refine mul_le_mul (hub j) ((Finset.abs_sum_le_sum_abs _ _).trans
                        (Finset.sum_le_sum fun k hk => ?_)) (abs_nonneg _) hδ.le
                      simp only [hBs, hA, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hk hj
                      have hjk : j ≠ k := fun h => hk.2 (h ▸ hj.2)
                      have hD := hg4 i b x hx j k hj.1.1 hk.1.1 hjk
                      rw [abs_mul]
                      exact mul_le_mul (hvb k) hD (abs_nonneg _) hδ.le
                  _ = (A.card : ℝ) * Bs.card * (δ * (δ * L)) := by
                      simp only [Finset.sum_const, nsmul_eq_mul]; ring
                  _ ≤ n C * dout * (δ * (δ * L)) := by
                      rw [hAcard]
                      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBcard (Nat.cast_nonneg _))
                        (by positivity)
                  _ = _ := by ring
              have key := AN _ (g i b) (hg2 i b) (hg3 i b) y u v _ hbox hM
              convert key using 2; ring
            have TAY : ∀ b : Bool, ∀ S : Finset κ, S ⊆ N →
                |∑ z, w z * φ b (zS b S z) - ∑ z, w z * φ b z - (if b then 1 - p else -p) *
                  ∑ C ∈ S, ∑ z, w z * (φ b (Function.update z C true) - φ b (Function.update z C false))|
                  ≤ |if b then 1 - p else -p| * (∑ C ∈ S, (n C : ℝ)) * dout * L * δ ^ 2 := by
              intro b S
              induction S using Finset.induction_on with
              | empty => intro _; simp [hzS]
              | insert C S hCS ih =>
                intro hsub
                have hCN : C ∈ N := hsub (Finset.mem_insert_self _ _)
                have hSN : S ⊆ N := (Finset.subset_insert _ _).trans hsub
                have e1 : ∀ z b', zS b (insert C S) (Function.update z C b') = zS b S (Function.update z C b) := by
                  intro z b'; funext D
                  by_cases hD : D = C
                  · subst hD; simp [hzS, hCS]
                  · simp [hzS, hD, Function.update_of_ne hD]
                have e2 : ∀ z b', zS b S (Function.update z C b') = Function.update (zS b S z) C b' := by
                  intro z b'; funext D
                  by_cases hD : D = C
                  · subst hD; simp [hzS, hCS]
                  · simp [hzS, hD, Function.update_of_ne hD]
                have key1 : ∑ z, w z * φ b (zS b (insert C S) z) - ∑ z, w z * φ b (zS b S z) =
                    (if b then 1 - p else -p) * ∑ z, w z * (φ b (Function.update (zS b S z) C true) -
                      φ b (Function.update (zS b S z) C false)) := by
                  rw [L1 (fun z => φ b (zS b (insert C S) z)) C, L1 (fun z => φ b (zS b S z)) C,
                    ← Finset.sum_sub_distrib, Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun z _ => ?_)
                  simp only [e1, e2]
                  cases b <;> simp <;> ring
                have key2 : |∑ z, w z * (φ b (Function.update (zS b S z) C true) -
                      φ b (Function.update (zS b S z) C false)) -
                    ∑ z, w z * (φ b (Function.update z C true) - φ b (Function.update z C false))|
                    ≤ (n C : ℝ) * dout * L * δ ^ 2 := by
                  rw [← Finset.sum_sub_distrib]
                  simp only [← mul_sub]
                  apply hEabs
                  intro z
                  have := PW b C S z hCN hSN hCS
                  convert this using 2; ring
                have ih' := ih hSN
                rw [Finset.sum_insert hCS, Finset.sum_insert hCS]
                set s := (if b then 1 - p else -p)
                have := abs_mul s (∑ z, w z * (φ b (Function.update (zS b S z) C true) -
                      φ b (Function.update (zS b S z) C false)) -
                    ∑ z, w z * (φ b (Function.update z C true) - φ b (Function.update z C false)))
                have hs0 : 0 ≤ |s| := abs_nonneg _
                have := mul_le_mul_of_nonneg_left key2 hs0
                calc _ = |(∑ z, w z * φ b (zS b S z) - ∑ z, w z * φ b z - s *
                      ∑ C ∈ S, ∑ z, w z * (φ b (Function.update z C true) - φ b (Function.update z C false)))
                      + s * (∑ z, w z * (φ b (Function.update (zS b S z) C true) -
                      φ b (Function.update (zS b S z) C false)) -
                    ∑ z, w z * (φ b (Function.update z C true) - φ b (Function.update z C false)))| := by
                      congr 1; rw [← sub_add_cancel (∑ z, w z * φ b (zS b (insert C S) z))
                        (∑ z, w z * φ b (zS b S z)), key1]; ring
                  _ ≤ _ := abs_add_le _ _
                  _ ≤ |s| * (∑ C ∈ S, (n C : ℝ)) * dout * L * δ ^ 2 + |s| * ((n C : ℝ) * dout * L * δ ^ 2) := by
                      rw [abs_mul]; linarith
                  _ = _ := by ring
            have hfin : ∀ b z, φ b (zS b N z) = f i (fun _ => b) := by
              intro b z
              apply hNI
              intro j hj
              rcases hj with rfl | hadj
              · simp [unitTreatment, hC0]
              · simp only [unitTreatment, Function.update_apply, hzS]
                by_cases h0 : c j = C0
                · simp [h0]
                · have : c j ∈ N := by
                    simp only [hN, clusterNeighbors, Finset.mem_erase, Finset.mem_image]
                    exact ⟨h0, j, (G.mem_neighborFinset i j).mpr hadj, rfl⟩
                  simp [h0, this]
            have stepB : ∀ (h : (κ → Bool) → ℝ) (C : κ), ∑ z, w z * (eta p z C * h z) =
                ∑ z, w z * (h (Function.update z C true) - h (Function.update z C false)) := by
              intro h C
              rw [L1 _ C]
              refine Finset.sum_congr rfl (fun z _ => ?_)
              have hp' : p ≠ 0 := hp0.ne'
              have h1p : (1:ℝ) - p ≠ 0 := by linarith
              simp only [eta, ind, Function.update_self, if_true, Bool.false_eq_true, if_false]
              congr 1
              field_simp
              ring
            have stepA : ∀ z, p * ((eta p (unitTreatment c (Function.update z C0 true)) i +
                  xi p (unitTreatment c (Function.update z C0 true)) i *
                  ∑ C ∈ N, eta p (Function.update z C0 true) C) * f i (unitTreatment c (Function.update z C0 true)))
                + (1 - p) * ((eta p (unitTreatment c (Function.update z C0 false)) i +
                  xi p (unitTreatment c (Function.update z C0 false)) i *
                  ∑ C ∈ N, eta p (Function.update z C0 false) C) * f i (unitTreatment c (Function.update z C0 false)))
                = φ true z - φ false z + (1 - p) * ∑ C ∈ N, eta p z C * φ true z
                  + p * ∑ C ∈ N, eta p z C * φ false z := by
              intro z
              have hs : ∀ b, ∑ C ∈ N, eta p (Function.update z C0 b) C = ∑ C ∈ N, eta p z C := fun b =>
                Finset.sum_congr rfl (fun C hC => by simp only [eta, Function.update_of_ne (hNne C hC)])
              rw [hs, hs, ← Finset.sum_mul, ← Finset.sum_mul]
              have hval : ∀ b, unitTreatment c (Function.update z C0 b) i = b := fun b => by
                simp [unitTreatment, hC0]
              simp only [eta, xi, hval]
              rw [show f i (unitTreatment c (Function.update z C0 true)) = φ true z from rfl,
                show f i (unitTreatment c (Function.update z C0 false)) = φ false z from rfl]
              generalize φ true z = A
              generalize φ false z = B
              generalize ∑ C ∈ N, eta p z C = Sg
              have hp' : p ≠ 0 := hp0.ne'
              have h1p : (1:ℝ) - p ≠ 0 := by linarith
              simp only [ind, if_true, Bool.false_eq_true, if_false]
              field_simp
              ring
            rw [L1 _ C0]
            rw [Finset.sum_congr rfl (fun z _ => congrArg (w z * ·) (stepA z))]
            have lin : ∑ z, w z * (φ true z - φ false z + (1 - p) * ∑ C ∈ N, eta p z C * φ true z
                  + p * ∑ C ∈ N, eta p z C * φ false z) =
                ∑ z, w z * φ true z - ∑ z, w z * φ false z
                + (1 - p) * ∑ C ∈ N, ∑ z, w z * (eta p z C * φ true z)
                + p * ∑ C ∈ N, ∑ z, w z * (eta p z C * φ false z) := by
              simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
              rw [Finset.sum_comm (f := fun z C => w z * ((1 - p) * (eta p z C * φ true z))),
                Finset.sum_comm (f := fun z C => w z * (p * (eta p z C * φ false z)))]
              congr 1; congr 1
              · exact Finset.sum_congr rfl (fun C _ => Finset.sum_congr rfl (fun z _ => by ring))
              · exact Finset.sum_congr rfl (fun C _ => Finset.sum_congr rfl (fun z _ => by ring))
            rw [lin]
            simp only [stepB]
            have T1 := TAY true N le_rfl
            have T0 := TAY false N le_rfl
            simp only [hfin, hEconst, if_true, Bool.false_eq_true, if_false, hsumn] at T1 T0
            rw [abs_of_pos (by linarith : (0:ℝ) < 1 - p)] at T1
            rw [abs_neg, abs_of_pos hp0] at T0
            have := abs_sub (f i (fun _ => true) - ∑ z, w z * φ true z - (1 - p) *
                  ∑ C ∈ N, ∑ z, w z * (φ true (Function.update z C true) - φ true (Function.update z C false)))
              (f i (fun _ => false) - ∑ z, w z * φ false z - -p *
                  ∑ C ∈ N, ∑ z, w z * (φ false (Function.update z C true) - φ false (Function.update z C false)))
            calc _ = |(f i (fun _ => true) - ∑ z, w z * φ true z - (1 - p) *
                  ∑ C ∈ N, ∑ z, w z * (φ true (Function.update z C true) - φ true (Function.update z C false))) -
                  (f i (fun _ => false) - ∑ z, w z * φ false z - -p *
                  ∑ C ∈ N, ∑ z, w z * (φ false (Function.update z C true) - φ false (Function.update z C false)))| := by
                    congr 1; ring
              _ ≤ _ := this
              _ ≤ (1 - p) * dout * dout * L * δ ^ 2 + p * dout * dout * L * δ ^ 2 := add_le_add T1 T0
              _ = _ := by ring
          have hdn : bernExp p (dnCluster G c p f) = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ z, w z *
              ((eta p (unitTreatment c z) i + xi p (unitTreatment c z) i *
                ∑ C ∈ clusterNeighbors G c i, eta p z C) * f i (unitTreatment c z)) := by
            show ∑ z, w z * dnCluster G c p f z = _
            simp only [dnCluster, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun z _ => by ring))
          rw [hdn, ate, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => unit i))
