-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.embN_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:28:59.968161+00:00
-- url     : https://prove2.me/submissions/c3045a47-1254-4a3b-b3d7-78998d7e7fe8

import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_af.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_NrmAMemAdForms
import Theorems.hex_ae.hex_cf.Thm_Formalism_MainNotions_G_CmpJ_nrm_val_one
import Theorems.hex_33.hex_99.Thm_Formalism_MainNotions_G_CmpJ_embN_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P)
variable {T : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))} {i : ℕ} {hi : i ≤ D.R.m} (eY : C.Y i ≃ Fr D i hi)
  {okW : D.what₂.places.Pl → Prop} {Ch : Type} (chOf : C.cls i → Ch)
  {lat : C.cls i → Submodule (𝓞 D.host.E) (Fin (D.R.N i) → D.host.E)}
  (K : ∀ β : Ch, LevelChart D T bad i hi (fun c : {c // chOf c = β} => C.stab i c.1) (fun c => lat c.1))
variable {M eY chOf K}
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (V : ValuationCompatibleChart M eY okW chOf K) (β : Ch) (X : DetTw (K β).lev (embT D) (cTw D i)) (x : (M.lat i).V)
    (cl : {c // chOf c = β}) : ∃ Q ∈ RatSpan D (M.lam i), ∀ z : Fr D i hi,
      embN M eY chOf K β X x cl z =
        (X.ch ((K β).y cl) : ℂ) * fnOf (gramC (gramN D i hi) (embT D)) (shiftOf (M.lam i)) 1 Q z := by
  obtain ⟨Q, hQ, hz⟩ := ((V.rat _).1 ⟨x, rfl⟩).2 cl.1
  refine ⟨Q, hQ, fun z => ?_⟩
  exact (embN_apply M eY chOf K β X x cl z).trans
    (nrm_val_one (D.R.N_pos i) _ (gramC (gramN D i hi) (embT D)) (M.lam i) (cTw D i) Q z _
      ((hz (eY.symm z)).trans (congrArg _ (eY.apply_symm_apply z))))
end Formalism.MainNotions.G.CmpJ
