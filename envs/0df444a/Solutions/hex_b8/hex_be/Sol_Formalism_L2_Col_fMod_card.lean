-- Prove2me | solution 1 for Formalism.L2.Col.fMod_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:00.863025+00:00
-- url     : https://prove2.me/submissions/d4b8f10a-654a-460e-8e0a-f1712b62830b

import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Theorems.hex_7f.hex_2e.Thm_Formalism_L2_Col_rll_psi_surj
import Theorems.hex_f1.hex_d8.Thm_Formalism_L2_Col_rll_psi_ker
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
namespace Formalism.L2.Col
theorem _root_.solution {P : Pl E} (hP : P ∈ ST) (hov : IsOver v P) (huniq : ∀ Q ∈ ST, IsOver v Q → Q = P) :
    Nat.card (fMod hc n ST v) = Nat.card (𝓞 E ⧸ P.asIdeal) := by
  set p := (Formalism.UG.latS (F := F) (v.adicCompletion F) (Formalism.BasicNotions.intV E v) (baseKer E n ST)).comap
    (baseDualV hc n ST v).subtype with hp
  have e : p.toAddSubgroup = (rll_psi hc n v h P).ker := by
    ext x
    rw [AddMonoidHom.mem_ker, rll_psi_ker hc n v h hP huniq]
    rfl
  calc Nat.card (fMod hc n ST v) = Nat.card (baseDualV hc n ST v ⧸ p.toAddSubgroup) := rfl
    _ = Nat.card (baseDualV hc n ST v ⧸ (rll_psi hc n v h P).ker) := by rw [e]
    _ = _ := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ (rll_psi_surj hc n v h hov)).toEquiv
end Formalism.L2.Col
