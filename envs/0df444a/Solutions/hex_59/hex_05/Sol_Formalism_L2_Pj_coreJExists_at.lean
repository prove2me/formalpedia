-- Prove2me | solution 1 for Formalism.L2.Pj.coreJExists_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:43:22.92429+00:00
-- url     : https://prove2.me/submissions/e3edaed2-af42-48c3-94bd-7f90dc0480c9

import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_84.hex_a8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreAt
import Theorems.hex_2d.hex_ef.Thm_Formalism_L2_Pj_parAt_pins
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_58.Thm_Formalism_L2_Pj_lawsJ_coreJOf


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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
variable (D : D7) (hF : OFull D) (hz : OZeta D) (hN : N1ab) (l : Level (hostOfRecord D))
  (hl : l.M = D.host.g 0 * D.host.g 1 ∧ l.A = 1)
namespace Formalism.L2.Pj
theorem _root_.solution (hN1c : N1c) (pb : Fin 2 → HeightOneSpectrum (𝓞 D.host.K))
    (hg : ∀ k, ((D.host.g k : ℕ) : 𝓞 D.host.K) ∈ (pb k).asIdeal)
    (hb : l.Mb = ∏ k, (pb k).asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)))
    (chiW : ℕ → ((parAt D hF hz hN l hl).c.F →+* ℂ) → (AE D)ˣ →* Circle)
    (L : LawsJRest hN1c (parAt D hF hz hN l hl) (parAt_pq D hF hz hN l hl) chiW) :
    ∃ T : CoreJ D, LawsJ T ∧ T.pb = pb ∧ T.Q = parAt D hF hz hN l hl ∧ HEq T.chiW chiW := by
  have h := lawsJ_coreJOf L (parAt_pins D hF hz hN l hl)
  exact ⟨{ coreJOf L with toCore := { (coreJOf L).toCore with pb := pb } },
    { h with toLawsM := { h.toLawsM with half := ⟨hg, hb⟩ } }, rfl, rfl, HEq.rfl⟩
end Formalism.L2.Pj
