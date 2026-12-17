-- Prove2me | solution 1 for TargetingNoTransfers.group_value_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:00:07.903487+00:00
-- url     : https://prove2.me/submissions/083854cc-9721-4ef1-87d2-a1241cd38012

import Definitions.hex_93.hex_7a.Def_TargetingNoTransfers_Groups
open MeasureTheory TargetingNoTransfers

theorem solution {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (s : Pt N) (hs : ∀ i, 0 ≤ s i) :
    groupValue GP r s ≤ ∑ i, vGroup GP r i * s i := by
  classical
  obtain ⟨hN, _, hπ, _, _, hprob, hlam, _⟩ := hGP
  obtain ⟨_, hnon, C, hC⟩ := hlam r
  have hmeas : MeasurableSet (simplex N) := by
    change MeasurableSet ({x : Pt N | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i = 1})
    apply MeasurableSet.inter
    · simp_rw [Set.ofPred_forall]; exact MeasurableSet.iInter (fun i => measurableSet_le (by fun_prop) (by fun_prop))
    · exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hAE : ∀ᵐ θ ∂(GP.G r), θ ∈ simplex N :=
    (ae_restrict_mem hmeas).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have hmax (θ : Pt N) (hθ : θ ∈ simplex N) (i : Fin N) : GP.lam r θ * θ i ≤ vGroup GP r i := by
    unfold vGroup
    refine le_csSup ?_ ⟨θ,hθ,rfl⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht1 : t i ≤ 1 := ht.2 ▸ Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)
    exact (mul_le_of_le_one_right (hnon t ht) ht1).trans (hC t ht)
  have hpos (i : Fin N) : 0 ≤ vGroup GP r i := by
    have he : basisVec i ∈ simplex N := by
      constructor
      · intro j; simp [basisVec,mk]; split <;> norm_num
      · simp [basisVec,mk]
    exact (mul_nonneg (hnon _ he) (he.1 i)).trans (hmax _ he i)
  let cap := (GP.pi r)⁻¹ • s
  have zeroFeas : IsFeasible1 (GP.G r) cap (fun _ => 0) := by
    refine ⟨fun _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun i => ⟨by simp, ?_⟩⟩
    simp [cap, (hs i), mul_nonneg (inv_nonneg.mpr (hπ r).le) (hs i)]
  have bound : value1 (GP.G r) (GP.lam r) cap ≤ ∑ i, vGroup GP r i * cap i := by
    unfold value1
    apply csSup_le
    · exact ⟨_, (fun _ => 0), zeroFeas, rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    have hint (i : Fin N) := (hx.2.2 i).1.const_mul (vGroup GP r i)
    calc
      _ ≤ ∫ θ, ∑ i, vGroup GP r i * x θ i ∂(GP.G r) := by
        refine integral_mono_of_nonneg ?_ (integrable_finsetSum _ (fun i _ => hint i)) ?_
        · filter_upwards [hAE] with θ ht
          exact mul_nonneg (hnon θ ht) (Finset.sum_nonneg fun i _ => mul_nonneg (ht.1 i) (hx.1 θ ht i))
        · filter_upwards [hAE] with θ ht
          simp only [dot,Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i _
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hmax θ ht i) (hx.1 θ ht i)
      _ = _ := integral_finsetSum _ (fun i _ => hint i)
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hx.2.2 i).2 (hpos i)
  calc
    groupValue GP r s ≤ GP.pi r * ∑ i, vGroup GP r i * cap i := mul_le_mul_of_nonneg_left bound (hπ r).le
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change GP.pi r * (_ * ((GP.pi r)⁻¹ * s i)) = _
      field_simp [(hπ r).ne']
