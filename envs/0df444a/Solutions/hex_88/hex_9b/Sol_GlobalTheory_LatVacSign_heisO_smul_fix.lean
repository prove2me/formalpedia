-- Prove2me | solution 1 for GlobalTheory.LatVacSign.heisO_smul_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:49:32.028432+00:00
-- url     : https://prove2.me/submissions/f610b280-5cde-4ee9-93dd-a84e1eabe440

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_56.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrPt
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_ef.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTraceStatement
import Definitions.hex_7d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJetGaussianEntireOriginGridFrames
import Definitions.hex_3d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFacts
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergOperatorFinitePartLatticeVacuumSign
import Theorems.hex_e7.hex_7a.Thm_GlobalTheory_LatVacSign_char_symplOH_smul
import Theorems.hex_eb.hex_67.Thm_P2M_GlobalTheory_LatVacSign_smul_mem_latO__109775205498
import Theorems.hex_ee.hex_8b.Thm_GlobalTheory_LatVacSign_mem_fixGroup
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_15.hex_f4.Thm_GlobalTheory_LatVac_le_of_two_of_half
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LatVacSign
variable {D : D7} {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.LatVacSign
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) (hS : IsSelfDualC S ΛS)
    (hT : IsSelfDualC T ΛT) (w : 𝓞 D.host.E) {n : ℤ} (hw : (w : D.host.E) * star (w : D.host.E) = 2 * n)
    {u : WO S T}
    (hu : u ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True)
    (f : WO S T → ℂ)
    (hf : IsLatVac (heisO ψ S T)
      (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True) f) :
    heisO ψ S T (incA D (w : D.host.E) • u) f = f := by
  have hΛ : ∀ x ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True),
      ∀ y ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True),
      ψ (symplOH S T (incA D (w : D.host.E) • x) (incA D (w : D.host.E) • y)) = 1 :=
    fun x hx y hy => char_symplOH_smul hψ hS hT hw hx hy
  have h2 : ∀ u ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True),
      2 • u ∈ fixGroup ψ _ _ hΛ := by
    intro u hu
    refine mem_fixGroup.2 ⟨nsmul_mem hu 2, fun f hf => ?_⟩
    have e : incA D (w : D.host.E) • (2 • u) = 2 • (incA D (w : D.host.E) • u) := by
      rw [two_nsmul, two_nsmul, smul_add]
    rw [e]
    exact hf.1 _ (smul_mem_latO' w hu)
  have hh : ∀ e, IsSplitIdem D e →
      ∀ u ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True),
      IsHalf e u → u ∈ fixGroup ψ _ _ hΛ := by
    intro e he u hu hh
    refine mem_fixGroup.2 ⟨hu, fun f hf => hf.2 e he _ (smul_mem_latO' w hu) fun i j => ?_⟩
    rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm, hh i j]
  exact (mem_fixGroup.1 (GlobalTheory.LatVac.le_of_two_of_half _ h2 hh hu)).2 f hf
end GlobalTheory.LatVacSign
