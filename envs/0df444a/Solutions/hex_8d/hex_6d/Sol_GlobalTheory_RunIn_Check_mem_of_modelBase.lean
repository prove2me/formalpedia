-- Prove2me | solution 1 for GlobalTheory.RunIn.Check.mem_of_modelBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:52:36.454575+00:00
-- url     : https://prove2.me/submissions/d6ea428e-507d-418e-ab19-292a603ec757

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_82.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongrOfDvdModulus
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsLawsCoreGamAt
import Theorems.hex_6d.hex_af.Thm_GlobalTheory_FrameUnif_congr_of_dvd_modulus
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunIn GlobalTheory.RunIn.Check
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
variable {D : D7}
namespace GlobalTheory.RunIn.Check
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {r g : ℕ} {ty : Fin g → (E →+* ℂ)} {σ' : KA l →+* ℂ}
    {F : FamilyUnif Xo σ' ty} {M : ModelsOf F r} (hM : ModelBase M) (hA : l.A ∣ l.M) (k : Fin F.n)
    (γ : GL (Fin r) E) (hγ : IsUStab (M.X k).Gm (M.X k).Λ γ)
    (h : ∀ x ∈ (M.X k).Λ, ∃ y ∈ (M.X k).Λ, Matrix.mulVec (γ : Matrix (Fin r) (Fin r) E) x - x = (l.M : E) • y) :
    γ ∈ (M.X k).Γ :=
  (hM.gam k γ).2 ⟨hγ, fun a _ => GlobalTheory.FrameUnif.congr_of_dvd_modulus _ (M.φ k) _ dvd_rfl h a,
    fun a => GlobalTheory.FrameUnif.congr_of_dvd_modulus _ (M.φ k) _ hA h a⟩
end GlobalTheory.RunIn.Check
