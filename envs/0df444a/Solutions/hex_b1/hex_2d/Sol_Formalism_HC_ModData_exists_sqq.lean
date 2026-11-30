-- Prove2me | solution 1 for Formalism.HC.ModData.exists_sqq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:50:34.365184+00:00
-- url     : https://prove2.me/submissions/b14b7a8c-49da-4a98-adcd-79724b1ad6c0

import Definitions.hex_48.hex_f9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_OfCharFrame
import Definitions.hex_c6.hex_2c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_AnyFrame
import Theorems.hex_bb.hex_df.Thm_Formalism_HC_ModData_psQ
import Theorems.hex_51.hex_ee.Thm_Formalism_HC_CharData_exists_sqq
import Theorems.hex_af.hex_bd.Thm_Formalism_HC_EvenData_exists_sqq
import Theorems.hex_08.hex_07.Thm_Formalism_HC_EvenData_psQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HC
open Formalism.FrobeniusOrbits
attribute [instance] ModData.grp
open Formalism.HC.ModData
variable (D : ModData)
variable {q d : ℕ} (hH : HostHyp q d)
variable (hc : Nat.Coprime D.m (q * d))
variable (he : 2 ≤ D.e) (hs : ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ D.m → jacobiSym (-(d : ℤ)) l = 1)
namespace Formalism.HC.ModData
theorem _root_.solution : ∃ s : (D.host hH hc he hs).E, s ^ 2 = -((D.host hH hc he hs).q : (D.host hH hc he hs).E) ∧
    ∀ σ : (D.host hH hc he hs).E ≃ₐ[ℚ] (D.host hH hc he hs).E,
      σ s = (((((D.host hH hc he hs).gal σ).1.1 : ℤˣ) : ℤ) : (D.host hH hc he hs).E) * s :=
  (D.charData hH hc he hs).exists_sqq (D.psQ hH hc he hs)
end Formalism.HC.ModData
