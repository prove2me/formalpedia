-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.Supp.supp_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:32:29.418363+00:00
-- url     : https://prove2.me/submissions/da47ee17-1141-451a-95ea-22041477aab0

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
import Definitions.hex_4b.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialUnitarySupportProduct
import Theorems.hex_bd.hex_93.Thm_GlobalTheory_CompanionTheory_SaGen_Supp_trunc_mul_trunc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_48.hex_8d.Thm_GlobalTheory_CompanionTheory_Sa2Prod_truncHA_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.Supp
open GlobalTheory.CompanionTheory.Sa2Prod
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SaGen.Supp
theorem _root_.solution (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) {a b : AF F}
    (ha : a * a = a) (hb : b * b = b) (hab : a * b = 0) {g : HA (AF F) σ J} (hg : g ∈ SUSupp σ J (a + b)) :
    ∃ x ∈ SUSupp σ J a, ∃ y ∈ SUSupp σ J b, g = x * y := by
  have ha' : algebraMap (AF F) (AF F ⊗[F] E) a * algebraMap (AF F) (AF F ⊗[F] E) a =
      algebraMap (AF F) (AF F ⊗[F] E) a := by rw [← map_mul, ha]
  have hb' : algebraMap (AF F) (AF F ⊗[F] E) b * algebraMap (AF F) (AF F ⊗[F] E) b =
      algebraMap (AF F) (AF F ⊗[F] E) b := by rw [← map_mul, hb]
  refine ⟨truncHA σ J ha' g, truncHA_mem σ J ha' hg.1, truncHA σ J hb' g, truncHA_mem σ J hb' hg.1, ?_⟩
  refine Subtype.ext (Units.ext ?_)
  refine (trunc_mul_trunc (c := algebraMap (AF F) (AF F ⊗[F] E) a) (d := algebraMap (AF F) (AF F ⊗[F] E) b)
    (by rw [← map_mul, hab, map_zero]) ?_).symm
  ext i j
  have := hg.2 i j
  rw [map_add] at this
  rw [Matrix.smul_apply, smul_eq_mul]
  exact this
end GlobalTheory.CompanionTheory.SaGen.Supp
