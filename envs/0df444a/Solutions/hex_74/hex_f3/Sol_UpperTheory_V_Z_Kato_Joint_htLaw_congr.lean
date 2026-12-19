-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Joint.htLaw_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T18:31:05.03511+00:00
-- url     : https://prove2.me/submissions/2271c5d2-fcfd-4332-971f-fbf4fa386e41

import Definitions.hex_e2.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_ThickFrames
import Definitions.hex_0c.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_HtLawCongr
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4
open scoped Matrix MatrixGroups
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Joint
namespace UpperTheory.V.Z.Kato.Joint
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime] {A : ValuationSubring Ω} {c : Coef l}
    {Z : ∀ r : ℕ, G ℚ Ω → (ZMod (l ^ r))ˣ → Qbar l} {j : Ω →+* Qbar l} {m₀ c₀ : ℕ}
    {R R' : ∀ m : ℕ, DirichletCharacter (Qbar l) (l ^ m) → Qbar l → Qbar l} (h : HTLawCsOfCoef A c Z j m₀ c₀ R)
    (hR : ∀ m, 1 ≤ m → ∀ ψ z, R m ψ z = R' m ψ z) : HTLawCsOfCoef A c Z j (max m₀ 1) c₀ R' := by
  obtain ⟨ζ, hζ, hm⟩ := h
  refine ⟨ζ, hζ, fun m hm1 => ?_⟩
  obtain ⟨ι, x, P, o, hP, hψ⟩ := hm m (le_trans (le_max_left _ _) hm1)
  refine ⟨ι, x, P, o, hP, fun ψ hprim => ?_⟩
  rw [← hR m (le_trans (le_max_right _ _) hm1)]
  exact hψ ψ hprim
end UpperTheory.V.Z.Kato.Joint
