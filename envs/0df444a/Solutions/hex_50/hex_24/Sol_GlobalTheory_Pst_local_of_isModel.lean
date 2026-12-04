-- Prove2me | solution 1 for GlobalTheory.Pst.local_of_isModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:26:39.374917+00:00
-- url     : https://prove2.me/submissions/745aa007-b2cb-45d7-b27d-f528def24149

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_de.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemFiniteCocyclesIffBcrisTensorCoboundary
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Theorems.hex_2c.hex_70.Thm_GlobalTheory_Pst_IsModel_isCrysAt_iff
import Theorems.hex_8b.hex_cd.Thm_GlobalTheory_Pst_IsModel_isdRAt_iff
import Theorems.hex_46.hex_86.Thm_GlobalTheory_Pst_IsModel_isPotCrysAt_iff
import Theorems.hex_7b.hex_8a.Thm_GlobalTheory_Pst_isJumpE_iff
import Theorems.hex_65.hex_e9.Thm_GlobalTheory_Pst_count_jumpsW
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_Pst_isCrysW_iff
import Theorems.hex_ec.hex_43.Thm_GlobalTheory_Pst_isPotCrysW_iff
import Theorems.hex_f5.hex_e3.Thm_GlobalTheory_Pst_isdRW_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.CoeffExt
open Formalism.MainNotions.N (mapRep iotaOQ LocTie)
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable [NumberField E]
variable {pl : HeightOneSpectrum (𝓞 E) → ValuationSubring Ω}
  {br : ∀ w : HeightOneSpectrum (𝓞 E), w ∈ placesOver E l → LocBridge l E Ω (Dec (F := E) (pl w)) O}
  (hpl : ∀ w, IsPlaceOver (pl w) w) (hbr : ∀ w hw, Induces (br w hw))
include hpl hbr
namespace GlobalTheory.Pst
theorem _root_.solution {m : ℕ} {r : G E Ω →* GL (Fin m) (Om l)} {w : HeightOneSpectrum (𝓞 E)}
    {hw : w ∈ placesOver E l} {L : FinExt l} {r' : ↥(Dec (F := E) (pl w)) →* GL (Fin m) ↥L.1}
    (h : IsModel (br w hw) (resDec pl r w) L r') :
    (IsCrysW P pl br r w ↔ (br w hw).IsCrysE P L r') ∧
    (IsdRW P pl br r w ↔ (br w hw).IsdRE P L r') ∧
    (IsPotCrysW P pl br r w ↔ (br w hw).IsPotCrysE P L r') ∧
    ∀ (τ : E →+* Om l) (τ' : ↥(br w hw).Kw.1 →ₐ[ℚ_[l]] ↥L.1), IsInduced (br w hw) τ τ' →
      ((br w hw).IsdRE P L r' → ∀ a : ℤ, a ∈ jumpsW P pl br r τ ↔ (br w hw).IsJumpE P L r' τ' a) ∧
      ((br w hw).IsdRE P L r' → ∀ a : ℤ,
        ((jumpsW P pl br r τ).count a : ℤ) = (br w hw).multE P L r' τ' a) := by
  refine ⟨(isCrysW_iff P pl br r hw).trans (h.isCrysAt_iff P),
    (isdRW_iff P pl br r hw).trans (h.isdRAt_iff P),
    (isPotCrysW_iff P pl br r hw).trans (h.isPotCrysAt_iff P),
    fun τ τ' hτ => ⟨fun hd a => ?_, fun hd a => count_jumpsW P hpl hbr h hd hτ a⟩⟩
  rw [isJumpE_iff P hd, ← count_jumpsW P hpl hbr h hd hτ a, ← Multiset.count_ne_zero]
  exact Nat.cast_ne_zero.symm
end GlobalTheory.Pst
