-- Prove2me | solution 1 for GlobalTheory.CuspRep.Central.finId_mem_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:28:17.828076+00:00
-- url     : https://prove2.me/submissions/fc6b588a-8bdf-46c4-b897-500770668f9d

import Mathlib
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_33.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QdetTopThreeOrders
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Theorems.hex_84.hex_41.Thm_GlobalTheory_CuspRep_Central_finId_mem_of_pow
import Theorems.hex_48.hex_5c.Thm_GlobalTheory_CuspRep_Central_exists_open
import Theorems.hex_71.hex_06.Thm_GlobalTheory_AdeleCocompact_isCompact_integral
import Theorems.hex_2a.hex_e0.Thm_GlobalTheory_CuspRep_RankOne_exists_open
import Theorems.hex_d7.hex_30.Thm_GlobalTheory_GLIntegral_isCompact_glSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.Central
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CuspRep.Central
theorem _root_.solution (π : CuspSub E a) (k : GL (Fin 1) (Af E))
    (hk : k ∈ GlobalTheory.GLIntegral.glSub (GlobalTheory.GLIntegral.intSubring E)) : finId E (GeneralLinearGroup.det k) ∈ scal π := by
  obtain ⟨U₀, hU₀, h⟩ := exists_open π
  let U : Subgroup (GL (Fin 1) (Af E)) := U₀.comap GeneralLinearGroup.det
  have hU : IsOpen (U : Set (GL (Fin 1) (Af E))) := hU₀.preimage GeneralLinearGroup.continuous_det
  have : T2Space (Af E) :=
    inferInstanceAs (T2Space (RestrictedProduct (fun v : HeightOneSpectrum (𝓞 E) => v.adicCompletion E)
      (fun v => (v.adicCompletionIntegers E : Set (v.adicCompletion E))) Filter.cofinite))
  set K : Subgroup (GL (Fin 1) (Af E)) := GlobalTheory.GLIntegral.glSub (GlobalTheory.GLIntegral.intSubring E)
  have : CompactSpace K := isCompact_iff_compactSpace.1
    (GlobalTheory.GLIntegral.isCompact_glSub _ (GlobalTheory.AdeleCocompact.isCompact_integral E))
  have : Finite (K ⧸ U.subgroupOf K) := Subgroup.quotient_finite_of_isOpen _ (hU.preimage continuous_subtype_val)
  have hi := (Subgroup.finiteIndex_of_finite_quotient (H := U.subgroupOf K)).index_ne_zero
  obtain ⟨n, hn, -, h1⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi ⟨k, hk⟩
  refine finId_mem_of_pow π _ hn ⟨1, fun ψ hψ => ?_⟩
  rw [← map_pow, ← map_pow, one_smul]
  exact h _ h1 ψ hψ
end GlobalTheory.CuspRep.Central
