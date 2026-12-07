-- Prove2me | solution 1 for GlobalTheory.Core.Rk.TopLift.form_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:14.277307+00:00
-- url     : https://prove2.me/submissions/f5cfdca2-7bf9-402a-b84b-31c7346ad35b

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinnedWithFinIff
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_72.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalModel
import Definitions.hex_72.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionStar
import Definitions.hex_4f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsMemMultT
import Theorems.hex_08.hex_ed.Thm_P2M_GlobalTheory_Core_Rk_TopLift_exists_rat__87482c3508fa
import Theorems.hex_6d.hex_52.Thm_GlobalTheory_Core_Rk_TopLift_finPt_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.L2.Forms GlobalTheory.Core.Rk GlobalTheory.Core.Rk.Top
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.TopLift
open GlobalTheory.Mem.ColAd Filter Topology
variable {D : D7} {u : D.what₂.Word} {K : ClsPTied u} (θ : InfFam D)
variable {g : Formalism.UG.UPts (sigD D) (gramP D) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) → FrP D → ℂ}
namespace GlobalTheory.Core.Rk.TopLift
theorem _root_.solution (hθ : IsInfFam θ) (hg : g ∈ AdForms K.lev (embT D) (sgT u)) {γ : GA D D.sp.X'} (hγ : γ ∈ GQ D.sp.X')
    (h : GA D D.sp.X') : lT _ (infPt θ γ) (g (finPt (γ * h))) = g (finPt h) := by
  obtain ⟨δ, hδ, e1, e2⟩ := exists_rat' θ D.sp.X' (rankP D) hθ hγ
  funext y
  have := hg.1 δ hδ (finPt h) (finPt (γ * h)) 1 (by
    rw [finPt_mul, ← e1]
    exact (mul_one _).symm) (frL _ (infPt θ γ) y) y fun τ => congrArg (· * y.1 τ) (e2 τ)
  rw [map_one, Units.val_one, one_mul] at this
  exact this
end GlobalTheory.Core.Rk.TopLift
