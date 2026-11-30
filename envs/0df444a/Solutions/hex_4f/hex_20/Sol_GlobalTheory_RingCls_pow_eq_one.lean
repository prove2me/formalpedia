-- Prove2me | solution 1 for GlobalTheory.RingCls.pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:10:22.107528+00:00
-- url     : https://prove2.me/submissions/4214cdea-acdb-4d93-8ae4-4474a57e32e1

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
import Theorems.hex_34.hex_12.Thm_GlobalTheory_RingCls_art_eq_one
import Theorems.hex_88.hex_a7.Thm_GlobalTheory_RingCls_art_surjective
import Theorems.hex_38.hex_8f.Thm_GlobalTheory_RingCls_isRingKer_ringKer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions GlobalTheory.HeckeGal Filter Topology
open GlobalTheory GlobalTheory.RingCls
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable (c : Ω ≃+* Ω) (l : ℕ) (Q : Finset (HeightOneSpectrum (𝓞 E)))
namespace GlobalTheory.RingCls
theorem _root_.solution [(ringKer c l Q).FiniteIndex] (x : RingClass c l Q) : ∃ n : ℕ, x ^ (l ^ n) = 1 := by
  obtain ⟨B, _, _, φ, hB, -, -, -, e⟩ := isRingKer_ringKer c l Q
  obtain ⟨g, rfl⟩ := art_surjective c l Q x
  obtain ⟨n, hn⟩ := hB (φ g)
  exact ⟨n, by rw [← map_pow, art_eq_one, ← e, MonoidHom.mem_ker, map_pow, hn]⟩
end GlobalTheory.RingCls
