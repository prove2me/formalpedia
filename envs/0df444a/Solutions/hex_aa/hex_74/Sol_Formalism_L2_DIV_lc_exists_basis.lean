-- Prove2me | solution 1 for Formalism.L2.DIV.lc_exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:00:22.368141+00:00
-- url     : https://prove2.me/submissions/d5534217-ad2b-4d0d-a310-c72721a4da40

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4b.hex_36.Def_Lemmata_GeneralBFactSecondBisAlt_Imports
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Theorems.hex_65.hex_05.Thm_Formalism_L2_DIV_localized_eq_of_baseChange_eq
import Theorems.hex_78.hex_53.Thm_Formalism_L2_DIV_lc_atW_span
import Theorems.hex_32.hex_04.Thm_Formalism_L2_Col_exists_basis_atW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K]
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace Formalism.L2.DIV
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) {A : Submodule (𝓞 K) V} (hfg : A.FG)
    (hsp : Submodule.span K (A : Set V) = ⊤) :
    ∃ (κ : Type) (_ : Fintype κ) (bK : Module.Basis κ K V),
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal A = Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (Submodule.span (𝓞 K) (Set.range bK)) := by
  obtain ⟨κ, hκ, b, bK, hb⟩ := exists_basis_atW w hfg hsp
  refine ⟨κ, hκ, bK, localized_eq_of_baseChange_eq w ?_⟩
  rw [lc_atW_span]
  have h1 : Set.range bK = (atW w A).subtype '' Set.range b := by
    rw [← Set.range_comp]
    congr 1
    funext i
    exact hb i
  rw [h1, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
end Formalism.L2.DIV
