-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.embN_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:14:18.363132+00:00
-- url     : https://prove2.me/submissions/c458f98d-f6f6-428b-a222-92e658871832

import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_af.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_NrmAMemAdForms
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
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (X : ∀ β, DetTw (K β).lev (embT D) (cTw D i)) (x y : (M.lat i).V)
    (h : ∀ β, embN M eY chOf K β (X β) x = embN M eY chOf K β (X β) y) : x = y := by
  apply M.emb_inj i
  funext c z
  have h1 := congrFun (congrFun (h (chOf c)) ⟨c, rfl⟩) (eY z)
  rw [embN_apply, embN_apply, Equiv.symm_apply_apply] at h1
  exact mul_left_cancel₀ ((X (chOf c)).fac_ne _ _) h1
end Formalism.MainNotions.G.CmpJ
