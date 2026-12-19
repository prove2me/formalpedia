-- Prove2me | solution 1 for GlobalTheory.Ord2.es_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T07:07:39.561484+00:00
-- url     : https://prove2.me/submissions/e7470c2b-a38c-4ea9-81ef-a403975d395c

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_30.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BlochKatoCocycleUnramifiedAndGreenbergOrdinaryStatement
import Definitions.hex_c8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerVanishesOfDualVanishesStatement
import Definitions.hex_59.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StrictVanishingDualOfLiteratureStatement
import Definitions.hex_51.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerDualVanishesOfStrictStatement
import Definitions.hex_c3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocPublishedOfLitCoh
import Theorems.hex_ee.hex_4f.Thm_GlobalTheory_Ord2_localGaloisCohomology_of_galoisCohomology
import Theorems.hex_68.hex_c8.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual1
import Theorems.hex_e2.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dual1
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_31.hex_e0.Thm_GlobalTheory_T_blochKato_cocycle_unramified_and_greenbergOrdinary
import Theorems.hex_30.hex_8c.Thm_GlobalTheory_T_ordinarySelmer_dual_vanishes_of_strict
import Theorems.hex_76.hex_a4.Thm_GlobalTheory_T_ordinarySelmer_vanishes_of_dual_vanishes
import Theorems.hex_e2.hex_e3.Thm_GlobalTheory_T_strict_vanishing_dual_of_literature


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2
namespace GlobalTheory.Ord2
theorem _root_.solution : GlobalTheory.Mem.LiteralAutomorphy.LitCoh → ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l), Nf e S A W → ES W A → BlochKatoSelmerVanishes l (Loc.colRep W) := by
  intro hLit l _ Ω _ _ _ e S A W hNf hES c hc hBK
  have hStr : StrZero (dual1 W) A := GlobalTheory.T.strict_vanishing_dual_of_literature hLit l Ω e S A W hNf hES
  have hGrD : GrZero (dual1 W) A := GlobalTheory.T.ordinarySelmer_dual_vanishes_of_strict hLit l Ω e S A W hNf hES hStr
  have hGr : GrZero W A := GlobalTheory.T.ordinarySelmer_vanishes_of_dual_vanishes hLit l Ω e S A W hNf hGrD
  obtain ⟨hU, hG⟩ := GlobalTheory.T.blochKato_cocycle_unramified_and_greenbergOrdinary (localGaloisCohomology_of_galoisCohomology hLit) l Ω e S A W hNf c hc hBK
  exact hGr c hc hU hG
end GlobalTheory.Ord2
