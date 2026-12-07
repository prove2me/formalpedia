-- Prove2me | solution 1 for GlobalTheory.TrueGeo.BddFin.exists_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T18:59:50.442967+00:00
-- url     : https://prove2.me/submissions/8413dfe2-8ece-4347-a604-f165d781ab66

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuativeExtensionPoint
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundAffine
import Theorems.hex_56.hex_5c.Thm_GlobalTheory_TrueGeo_BddFin_exists_bound
import Theorems.hex_2a.hex_ae.Thm_GlobalTheory_TrueGeo_BddFin_nrmFin_pow
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_c8.hex_79.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_nsmul
import Theorems.hex_6c.hex_f1.Thm_GlobalTheory_ChowHt_IsChowFormCycle_nsmul
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_ee.hex_70.Thm_GlobalTheory_ProjVar_Var_nef_nsmul
import Theorems.hex_9c.hex_b2.Thm_GlobalTheory_TrueGeo_Base_isEqn_eqn
import Theorems.hex_d9.hex_96.Thm_GlobalTheory_TrueGeo_SmallSec_exists_lift
import Theorems.hex_48.hex_aa.Thm_GlobalTheory_TrueGeo_SmallSec_fnMap_surjective
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_TrueGeo_SmallSec_isPreimmersion_j
import Theorems.hex_13.hex_64.Thm_GlobalTheory_TrueGeo_SmallSec_j_gen_specializes
import Theorems.hex_e7.hex_6b.Thm_GlobalTheory_TrueGeo_SmallSec_mem_range_j
import Theorems.hex_5d.hex_5a.Thm_GlobalTheory_TrueGeo_SmallSec_regAt_fnMap_iff
import Theorems.hex_42.hex_17.Thm_GlobalTheory_TrueGeo_SmallSec_regAt_iff
import Theorems.hex_87.hex_4d.Thm_GlobalTheory_TrueGeo_SmallSec_regAt_pow
import Theorems.hex_25.hex_aa.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_fnMap
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_0d.hex_88.Thm_ReciprocityTheory_Gal_mem_riemannRochSpace_iff_regularAt_everywhere
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.BddFin
open SmallSec
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.TrueGeo.BddFin
theorem _root_.solution {C : CxSt F} {Y : Var F} {A : Adl C Y} {M : TrueGeo.Model Y} {L : HermLB M.p} {k : ℕ+}
    {cf : HeightOneSpectrum (𝓞 F) → ℝ} (hA : A.Induced M L k cf) {τ : ℕ} {f : Y.Fn} (hf : f ∈ A.secs τ) :
    ∃ a : 𝓞 F, a ≠ 0 ∧ ∀ v e y, NumberField.HeightOneSpectrum.adicAbv F v a * A.nrmFin v τ f e y ^ (A.n * k : ℕ) ≤
      Real.exp (-(τ * ((k : ℕ) * (A.n : ℕ) * cf v))) := by
  obtain ⟨_, r, hr, -, hfin⟩ := hA
  have := M.ar.isIntegral
  have := isPreimmersion_j M
  have : QuasiCompact M.p := by
    obtain ⟨N, c, hc, h⟩ := M.ar.isProjOver
    have := isProper_str (𝓞 F) N
    rw [← h]
    infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace M.p
  have hη := j_gen_specializes M
  choose t ht using fun i : L.B.ι => fnMap_surjective M.j hη ((f ^ (A.n : ℕ)) ^ (k : ℕ) * (r fun _ => i) ^ τ)
  have hmem {x : Y.X} {i : L.B.ι} (h : M.j x ∈ L.B.U i) :
      x ∈ (L.B.pull M.j).U fun _ => i := Set.mem_iInter.2 fun _ => h
  have hreg (x : Y.X) (i : L.B.ι) (h : M.j x ∈ L.B.U i) : RegAt (M.j x) (t i) := by
    have hu : A.D.IsEqn _ (eqn A.D x) := Base.isEqn_eqn _ _
    have hb := ((hu.nsmul τ).regularAt_iff).1 (Var.mem_riemannRochSpace_iff_regularAt_everywhere.1 hf _)
    rw [Units.val_pow_eq_pow_val] at hb
    rw [← regAt_fnMap_iff M.j hη, ht, ← regAt_iff hu (hr.isEqn _ x (hmem h)), pow_mul, ← mul_pow]
    exact regAt_pow hb _
  obtain ⟨a, ha, hb⟩ := exists_bound M.p L.B.U (exists_chart L.isLB) t fun i z hz h => by
    obtain ⟨z, rfl⟩ := mem_range_j M h
    exact hreg z i hz
  refine ⟨a, ha, fun v e y => ?_⟩
  obtain ⟨yt, h⟩ := exists_lift M e y
  obtain ⟨i, hi, h₁⟩ := hb v e yt (by rw [h, Category.assoc, M.pb.w, ← Category.assoc, y.2])
  have h₂ : M.j (below y.1) ∈ L.B.U i := by
    change below (y.1 ≫ M.j) ∈ _
    rw [← h]
    exact hi (x := spMap e.O.subtype (IsLocalRing.closedPoint _)) trivial
  rw [h] at h₁
  rw [nrmFin_pow A hf e y (hr.isEqn _ _ (hmem h₂)) (hfin v e y yt (fun _ => i) h hi), ← ht,
    valAt_fnMap _ _ _ (hreg _ i h₂), ← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (h₁ (hreg _ i h₂))
end GlobalTheory.TrueGeo.BddFin
