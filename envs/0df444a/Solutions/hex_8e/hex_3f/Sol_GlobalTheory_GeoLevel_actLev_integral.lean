-- Prove2me | solution 1 for GlobalTheory.GeoLevel.actLev_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T17:08:18.307796+00:00
-- url     : https://prove2.me/submissions/1f61b578-6eb6-4ec0-8677-a4dc175c95c3

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFramedPointOfLevelMove
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_23.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevActMemMlat
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Definitions.hex_35.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActLevMemCuspA
import Theorems.hex_fb.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_total
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_e3.hex_5f.Thm_Formalism_L2_PjFree_mem_cusp
import Theorems.hex_0c.hex_24.Thm_Formalism_L2_Pj_BaseRows_evalWD
import Theorems.hex_67.hex_3a.Thm_Formalism_L2_Pj_evalAt_actL
import Theorems.hex_73.hex_53.Thm_Formalism_L2_Pj_frMap_trans_id
import Theorems.hex_aa.hex_20.Thm_Formalism_L2_Pj_mem_cusp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_4e.hex_46.Thm_GlobalTheory_FormTies_LevelMove_integral_of_levR
import Theorems.hex_48.hex_53.Thm_GlobalTheory_FormTies_fromTest_mvPt
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.L2.Pj Formalism.IndefR.FWT
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel
variable {D : D7} {T : Core D} {j : ℕ} {G : Type} [Group G]
  {lev : G → ((T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La) × ((T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La)}
namespace GlobalTheory.GeoLevel
theorem _root_.solution (h : LawsM T) (hj : InR D j) (hL : ActLev (Xo := T.Q.Xo j) T.Q.c lev)
    {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ} (g : G) {f : T.R j} (hf : f ∈ T.cuspA j a n)
    (hint : ∀ la (y : T.PtM j la), 0 ≤ y.1 f) (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (y : T.PtM j la) :
    0 ≤ y.1 (actLev (Xo := T.Q.Xo j) T.Q.c lev g f) := by
  have hnat := ((mem_cusp _ _ _ _ _ _).1 hf).1.1
  obtain ⟨_, ⟨q, S, io, e, ho, y, hy, η, hη, rfl⟩, rfl⟩ := y
  let := io.toAlgebra
  have hmv := mvPt_spec hL.total g y.1
  let y' : IntFr (T.Q.Xo j) T.Q.c S io :=
    ⟨_, GlobalTheory.FormTies.fromTest_mvPt hL g y.2.1,
      GlobalTheory.FormTies.LevelMove.integral_of_levR _ _ _ _ _ _ (lev g) S io y.1 _ hmv y.2.2⟩
  have h0 : 0 ≤ nval S.V e (evI y' f) := hint la ⟨_, PtV.mk la ho y' hy () trivial, rfl⟩
  have e1 : evI y (actLev (Xo := T.Q.Xo j) T.Q.c lev g f) = evI y' f :=
    evalAt_actL hL (h.evalWD j hj) frMap_trans_id g hnat y.1
  show 0 ≤ nval S.V e (evI y (actLev (Xo := T.Q.Xo j) T.Q.c lev g f))
  rw [e1]
  exact h0
end GlobalTheory.GeoLevel
