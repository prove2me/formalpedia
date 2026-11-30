-- Prove2me | solution 1 for GlobalTheory.T.local_congruence_hom_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:14:41.007945+00:00
-- url     : https://prove2.me/submissions/b8e84c56-78d1-4a61-b288-90b07c3beba1

import Mathlib
import Definitions.hex_98.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCongruenceHomSurjective
import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_ad.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomVal
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCongruenceHomSurjectiveStatement
import Theorems.hex_de.hex_de.Thm_GlobalTheory_TamCnt_exists_congG_locHom_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (Λ : Submodule (𝓞 E) (Fin M → E)) (v : HeightOneSpectrum (𝓞 F)) (k : ℕ), ∀ (g : GL (Fin M) (Fv F v ⊗[F] E)), g ∈ GlobalTheory.TamCnt.locCong σ J Λ v k → ∃ h ∈ GlobalTheory.TamCnt.congG σ J Λ v k, GlobalTheory.TamCnt.locHom σ J v h = g := by
  first | exact @GlobalTheory.TamCnt.exists_congG_locHom_eq | exact GlobalTheory.TamCnt.exists_congG_locHom_eq | (intros; apply GlobalTheory.TamCnt.exists_congG_locHom_eq <;> assumption)
end _root_.GlobalTheory.T
