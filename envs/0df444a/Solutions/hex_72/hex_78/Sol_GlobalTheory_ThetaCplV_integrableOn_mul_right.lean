-- Prove2me | solution 1 for GlobalTheory.ThetaCplV.integrableOn_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:03:04.623025+00:00
-- url     : https://prove2.me/submissions/043dcc76-1499-4dd1-b546-92c362ac8569

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_ee.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianTwistToHermitian
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Theorems.hex_24.hex_ce.Thm_GlobalTheory_ThetaCplV_isFundamentalDomain_mul_right
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaCplV
open scoped ComplexConjugate
open GlobalTheory.ThetaFacCompl
open MeasureTheory
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant] {Γ : Subgroup G} [Countable Γ] {𝓕 : Set G}
namespace GlobalTheory.ThetaCplV
theorem _root_.solution {V : Type} [NormedAddCommGroup V] (h𝓕 : IsFundamentalDomain Γ 𝓕 μ)
    (f : G → V) (hf : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) (hi : IntegrableOn f 𝓕 μ) (g : G) :
    IntegrableOn (fun x => f (x * g)) 𝓕 μ := by
  have h1 : IntegrableOn f ((fun x => x * g) '' 𝓕) μ :=
    ((isFundamentalDomain_mul_right h𝓕 g).integrableOn_iff h𝓕 (fun γ x => by
      rw [Subgroup.smul_def, smul_eq_mul]; exact hf γ γ.2 x)).2 hi
  exact ((measurePreserving_mul_right μ g).integrableOn_image (measurableEmbedding_mulRight g)).1 h1
end GlobalTheory.ThetaCplV
