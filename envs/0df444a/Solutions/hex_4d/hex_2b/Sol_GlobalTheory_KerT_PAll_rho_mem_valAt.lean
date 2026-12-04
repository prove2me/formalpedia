-- Prove2me | solution 1 for GlobalTheory.KerT.PAll.rho_mem_valAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:19:53.625228+00:00
-- url     : https://prove2.me/submissions/1b10479c-8276-4d68-b32f-c0719fa55058

import Mathlib
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
import Definitions.hex_4b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PTermOfStd
import Theorems.hex_93.hex_f4.Thm_GlobalTheory_KerT_PAll_rho_inv_apply
import Theorems.hex_78.hex_5f.Thm_GlobalTheory_KerT_PAll_mem_localization_map
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_59.hex_af.Thm_Formalism_L2_Col_delAtr_gmap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
noncomputable section
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.PAll
variable {X : Fields} {n : ℕ}
namespace GlobalTheory.KerT.PAll
theorem _root_.solution (w : HeightOneSpectrum (𝓞 X.K)) (lam : X.Tau → DomWeight n) (γ : UF X.E n)
    (L : Submodule (𝓞 X.E) (Sp X.E n)) (y : VV X.K lam) :
    rhoVr X.emb lam (ufGL X.E n γ) y ∈ valAt w lam (gmap γ.1 L) ↔ y ∈ valAt w lam L := by
  unfold valAt
  rw [delAtr_gmap]
  exact mem_localization_map w ((rhoVr X.emb lam (ufGL X.E n γ)).restrictScalars (𝓞 X.K))
    (Function.LeftInverse.injective (rho_inv_apply lam γ)) _ y
end GlobalTheory.KerT.PAll
