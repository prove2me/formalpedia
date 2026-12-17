-- Prove2me | solution 1 for GlobalTheory.PolTensEven.eSec_rhoC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:08:13.128143+00:00
-- url     : https://prove2.me/submissions/e7c31705-769f-4e9c-9367-a0db885cf4e0

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
import Definitions.hex_30.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataPsiIsEven
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_f1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegenerationDataPsiEven
import Theorems.hex_06.hex_4f.Thm_GlobalTheory_PolTensEven_eta_one
import Theorems.hex_df.hex_15.Thm_GlobalTheory_KS_InvHom_inv_one
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.PolTensEven
open TopologicalSpace GlobalTheory.TensEven
variable {R : Type} [CommRing R] [IsDomain R] {Q : Data R} {D' : DegPre R} {r : ℕ}
namespace GlobalTheory.PolTensEven
theorem _root_.solution (pr : Fin r → (D'.P.A ⟶ Q.B)) (hpr : ∀ i, IsMonHom (pr i)) (p : (Fin r × Fin r) × Fin 2) :
    eSec D'.P.A ≫ rhoC pr p = (lift (1 : 𝟙_ (Over (Sp R)) ⟶ Q.B) (lift 1 1)).left := by
  have h1 : ∀ i, η[D'.P.A] ≫ pr i = 1 := fun i => by
    have := hpr i
    rw [IsMonHom.one_hom, eta_one]
  have h2 : ∀ i, η[D'.P.A] ≫ (pr i)⁻¹ = 1 := fun i => by rw [GrpObj.comp_inv, h1, inv_one]
  obtain ⟨⟨i, j⟩, s⟩ := p
  fin_cases s
  · show (η[D'.P.A]).left ≫ (lift (pr i) (lift (pr i)⁻¹ (pr j))).left = _
    rw [← Over.comp_left, comp_lift, comp_lift, h1, h2, h1]
  · show (η[D'.P.A]).left ≫ (lift (pr j) (lift (pr j)⁻¹ (pr i)⁻¹)).left = _
    rw [← Over.comp_left, comp_lift, comp_lift, h1, h2, h2]
end GlobalTheory.PolTensEven
