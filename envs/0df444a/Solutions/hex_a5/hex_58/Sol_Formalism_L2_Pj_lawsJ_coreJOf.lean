-- Prove2me | solution 1 for Formalism.L2.Pj.lawsJ_coreJOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:44:43.826262+00:00
-- url     : https://prove2.me/submissions/e9793ccc-2f76-45ce-ac3a-7972ba68eda0

import Definitions.hex_59.hex_2a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreExists
import Definitions.hex_e0.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadProofs
import Definitions.hex_49.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadQuot
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_b6.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnitIndepOfCharts
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Theorems.hex_a6.hex_50.Thm_Formalism_L2_Pj_lawsCore_coreOfP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open MeasureTheory
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {hN : N1c} {Q : Par D} {hpq : ∀ j, 1 ≤ (Q.Dw j).p + (Q.Dw j).q}
  {chiW : ℕ → (Q.c.F →+* ℂ) → (AE D)ˣ →* Circle}
namespace Formalism.L2.Pj
theorem _root_.solution (L : LawsJRest hN Q hpq chiW) (hQ : Q.Pins) : LawsJ (coreJOf L) := by
  have hS : ∀ j (hj : InR D j) σ, GoodEmb Q.c σ →
      PkgOKJ Q j σ (chiW j σ) (L.iota j hj).choose (pkgOfJ L j σ).1 (pkgOfJ L j σ).2 :=
    fun j hj σ hσ => (pkgExJ L j σ).choose_spec hj hσ
  have hC := lawsCore_coreOfP L.toBaseRows (fun j σ => (pkgOfJ L j σ).1)
    (fun j hj σ hσ => (hS j hj σ hσ).ok) hQ
  have hι : ∀ j (hj : InR D j), iotaOf L j = (L.iota j hj).choose := fun j hj => dif_pos hj
  exact
    { toLawsM := hC.toLawsM
      cUnit := fun _ _ _ _ _ => norm_one
      muVal := fun j hj σ hσ => (hS j hj σ hσ).muVal
      muConj := fun j hj σ hσ => L.muConj j hj σ hσ
      intAll := L.intAll
      modelW := fun j hj σ hσ => (hS j hj σ hσ).modelW
      familyUniformisationBasePointOrthogonal := fun j hj σ hσ => (hS j hj σ hσ).familyUniformisationBasePointOrthogonal
      kfHalf := fun j hj _ _ => L.kfHalf j hj
      adPin := fun j hj σ hσ => by
        show AdPin _ j σ _ (iotaOf L j)
        rw [hι j hj]
        exact (hS j hj σ hσ).adPin }
end Formalism.L2.Pj
