-- Prove2me | solution 1 for GlobalTheory.Pst.count_jumpsW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:16:04.588844+00:00
-- url     : https://prove2.me/submissions/fc4d11fb-4ba1-427a-9740-3a0c01f3f6c5

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_de.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemFiniteCocyclesIffBcrisTensorCoboundary
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Theorems.hex_31.hex_b9.Thm_GlobalTheory_Pst_IsJumpsAt_count_eq
import Theorems.hex_59.hex_f5.Thm_GlobalTheory_Pst_IsModel_exists_isJumpsAt
import Theorems.hex_db.hex_73.Thm_GlobalTheory_Pst_IsInduced_norm_lt_one_iff
import Theorems.hex_9a.hex_a5.Thm_GlobalTheory_Pst_isJumpsW_jumpsW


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
    (h : IsModel (br w hw) (resDec pl r w) L r') (hd : (br w hw).IsdRE P L r') {τ : E →+* Om l}
    {τ' : ↥(br w hw).Kw.1 →ₐ[ℚ_[l]] ↥L.1} (hτ : IsInduced (br w hw) τ τ') (a : ℤ) :
    ((jumpsW P pl br r τ).count a : ℤ) = (br w hw).multE P L r' τ' a := by
  obtain ⟨J, hJ⟩ := h.exists_isJumpsAt P hd hτ
  obtain ⟨w₂, hw₂, h₂⟩ := isJumpsW_jumpsW P pl br r ⟨J, w, hw, hJ⟩
  obtain rfl : w₂ = w := by
    obtain ⟨_, _, -, -, τ₂, t₂, -⟩ := h₂
    ext x
    rw [← t₂.norm_lt_one_iff (hpl w₂) (hbr w₂ hw₂), ← hτ.norm_lt_one_iff (hpl w) (hbr w hw)]
  exact h₂.count_eq P h hτ a
end GlobalTheory.Pst
