-- Prove2me | solution 1 for GlobalTheory.SobLoc.exists_adelic_chart
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:00:33.517283+00:00
-- url     : https://prove2.me/submissions/2d421600-4d5d-4d49-a6df-783b4fa7e038

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_e3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIteratedOneParameterSubgroups
import Definitions.hex_19.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralLeOfExpandingStatement
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeMulSetIntegralImage2OfForallLeStatement
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupSecondKindCoordinatesNearOneStatement
import Definitions.hex_ca.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevIteratedOneParameterSubgroupsWordsStatement
import Definitions.hex_d0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSobolevInequalityAdelicUnitary
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_2e.hex_ad.Thm_GlobalTheory_Member_Arch_archM_of_one
import Theorems.hex_a8.hex_ec.Thm_GlobalTheory_PointAtPlaceHom_infMat_mul
import Theorems.hex_3e.hex_08.Thm_GlobalTheory_PointAtPlaceHom_infMat_one
import Theorems.hex_a7.hex_78.Thm_GlobalTheory_PointAtPlaceHom_mul_mem_UH
import Theorems.hex_c7.hex_03.Thm_GlobalTheory_PointAtPlaceHom_one_mem_UH
import Theorems.hex_d1.hex_5b.Thm_GlobalTheory_RealLift_exists_real_lift
import Theorems.hex_ba.hex_14.Thm_GlobalTheory_SobLoc_continuous_arch
import Theorems.hex_3c.hex_38.Thm_GlobalTheory_SobLoc_exists_chart
import Theorems.hex_ef.hex_6f.Thm_GlobalTheory_SobLoc_exp_mem
import Theorems.hex_83.hex_cd.Thm_GlobalTheory_SobLoc_mulSingle_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SobLoc
open scoped Classical
variable {D : D7}
theorem solution {θ : InfFam D} (hθ : IsInfFam θ) (V : HSp D) (U : Subgroup (GA D V))
    (hU : IsOpen (U : Set (GA D V))) :
    ∃ (N : ℕ) (τs : Fin N → D.what₂.Tau) (Xs : Fin N → Mt V.rank) (s S K : ℝ) (W : Set (GA D V)),
      (∀ i, Xs i ∈ lieAt V (τs i)) ∧ 0 < s ∧ 0 ≤ K ∧ W ∈ nhds (1 : GA D V) ∧ ∀ x ∈ W,
      ∃ f : (Fin N → ℝ) → (Fin N → ℝ), ∃ a ∈ U, a ∈ GfC V ∧
        (∀ t ∈ Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) s), ‖f t‖ ≤ S ∧
          (List.ofFn fun i => oneP θ V (τs i) (Xs i) (f t i)).prod * x =
          (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod * a) ∧
        ∀ t ∈ Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) s),
          ∀ t' ∈ Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) s), ‖t - t'‖ ≤ K * ‖f t - f t'‖ := by
  have : IsTopologicalGroup (GA D V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA _ _
  obtain ⟨L, -, hmul, hc, hmem, hinv, hat, hdec, hcomm, hH⟩ := GlobalTheory.RealLift.exists_real_lift D θ V hθ
  obtain ⟨N, τs, Xs, s, S, K, W, hX, hs, hK, hW, h⟩ :=
    exists_chart (gramAt D V) (fun τ => (hH τ).1) fun τ => (hH τ).2
  let ar : GA D V → D.what₂.Tau → Mt V.rank := fun g τ => archM V (θ τ) g
  have car : Continuous ar := continuous_pi fun τ => continuous_arch hθ V τ
  have ar1 : ar 1 = 1 := funext fun τ => GlobalTheory.PointAtPlaceHom.infMat_one V (θ τ)
  have L1 : L 1 = 1 := by rw [← ar1]; exact hinv 1 (one_mem _)
  have cL : Continuous fun g => g * (L (ar g))⁻¹ := continuous_id.mul (hc.comp_continuous car hmem).inv
  have hprod : ∀ l : List (D.what₂.Tau → Mt V.rank), (∀ u ∈ l, u ∈ UG (gramAt D V)) →
      l.prod ∈ UG (gramAt D V) ∧ L l.prod = (l.map L).prod := by
    intro l hl
    induction l with
    | nil => exact ⟨fun τ => GlobalTheory.PointAtPlaceHom.one_mem_UH _, L1⟩
    | cons u l ih =>
      obtain ⟨i1, i2⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      have hu := hl u List.mem_cons_self
      rw [List.prod_cons, List.map_cons, List.prod_cons, hmul _ hu _ i1, i2]
      exact ⟨fun τ => GlobalTheory.PointAtPlaceHom.mul_mem_UH (hu τ) (i1 τ), rfl⟩
  have hΘ : ∀ t : Fin N → ℝ,
      (List.ofFn fun i => (Pi.mulSingle (τs i) (NormedSpace.exp (t i • Xs i)) : D.what₂.Tau → Mt V.rank)).prod ∈
        UG (gramAt D V) ∧
      L (List.ofFn fun i => (Pi.mulSingle (τs i) (NormedSpace.exp (t i • Xs i)) : D.what₂.Tau → Mt V.rank)).prod =
        (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod := by
    intro t
    obtain ⟨i1, i2⟩ := hprod
      (List.ofFn fun i => (Pi.mulSingle (τs i) (NormedSpace.exp (t i • Xs i)) : D.what₂.Tau → Mt V.rank))
      (List.forall_mem_ofFn_iff.2 fun i => mulSingle_mem (exp_mem (hH _).2 (hX i) _))
    refine ⟨i1, ?_⟩
    rw [i2, List.map_ofFn]
    congr 2
    funext i
    exact (hat _ _ (exp_mem (hH _).2 (hX i) _)).symm
  refine ⟨N, τs, Xs, s, S, K, ar ⁻¹' W ∩ (fun g => g * (L (ar g))⁻¹) ⁻¹' U, hX, hs, hK,
    Filter.inter_mem (car.continuousAt.preimage_mem_nhds (by rwa [ar1]))
      (cL.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simp [ar1, L1]))), fun x hx => ?_⟩
  obtain ⟨f, hf, hf'⟩ := h (ar x) hx.1 (hmem x)
  obtain ⟨a, ha, u, hu, rfl⟩ := hdec x
  have e1 : ar (a * u) = ar u := funext fun τ => by
    show archM V (θ τ) (a * u) = archM V (θ τ) u
    have := GlobalTheory.PointAtPlaceHom.infMat_mul V (θ τ) a u
    have h1 : archM V (θ τ) a = 1 := GlobalTheory.Member.Arch.archM_of_one V _ ha
    exact this.trans (by
      change archM V (θ τ) a * archM V (θ τ) u = _
      rw [h1, Matrix.one_mul])
  have e2 : L (ar (a * u)) = u := by rw [e1]; exact hinv u hu
  have haU : a ∈ U := by
    have := hx.2
    simp only [Set.mem_preimage, e2, mul_inv_cancel_right] at this
    exact this
  refine ⟨f, a, haU, ha, fun t ht => ⟨(hf t ht).1, ?_⟩, hf'⟩
  rw [← (hΘ t).2, ← (hf t ht).2, hmul _ (hΘ _).1 _ (hmem _), (hΘ _).2, e2, hcomm a ha u hu, mul_assoc]
