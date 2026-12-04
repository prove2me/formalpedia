-- Prove2me | solution 1 for GlobalTheory.Vert.finiteLenTwists_of_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:06:02.489722+00:00
-- url     : https://prove2.me/submissions/87c9a074-7055-42eb-8143-cc3a82adc8d6

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist
import Theorems.hex_d6.hex_53.Thm_GlobalTheory_Vert_exists_smulHom_pow_eq_zero
import Theorems.hex_98.hex_25.Thm_GlobalTheory_Twist_isFiniteQC_twist
import Theorems.hex_6b.hex_08.Thm_GlobalTheory_Twist_suppDim_twist
import Theorems.hex_08.hex_22.Thm_GlobalTheory_Twist_support_twist
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_6b.hex_49.Thm_GlobalTheory_finite_coh_of_isProjOver
import Theorems.hex_e3.hex_fd.Thm_GlobalTheory_isFiniteLength_of_isArtinianRing_annihilator
import Theorems.hex_59.hex_fc.Thm_GlobalTheory_isNoetherian_of_isProjOver
import Theorems.hex_1c.hex_0a.Thm_GlobalTheory_subsingleton_coh_of_isProjOver
import Theorems.hex_78.hex_1e.Thm_P2M_GlobalTheory_cohOn_toH__smul_89e6e45ccfe4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Vert
variable {X Y : Scheme.{0}} (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)]
variable {F G : X.Modules} {M N : LB X} {S : ShortComplex X.Modules}
variable {R}
namespace GlobalTheory.Vert
theorem _root_.solution [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    {f : X ⟶ Sp R} (hf : ∀ r, algebraMap R Γ(X, ⊤) r = f.appTop ((Scheme.ΓSpecIso (.of R)).inv r))
    (hp : IsProjOver f) [IsFiniteQC F] {n : ℕ} (hn : suppDim F < n) {a : R} (ha : a ≠ 0)
    (h : ∀ x ∈ support F, x ∉ X.basicOpen (algebraMap R Γ(X, ⊤) a)) : FiniteLenTwists R F := by
  intro M hM
  have := isNoetherian_of_isProjOver hp
  have := isFiniteQC_twist (F := F) hM
  refine ⟨fun i => ?_, n, fun i hi => subsingleton_coh_of_isProjOver hp _
    (((suppDim_twist hM).trans_lt hn).trans_le (by exact_mod_cast hi))⟩
  have := finite_coh_of_isProjOver hf (twist F M) hp i
  obtain ⟨m, hm⟩ := exists_smulHom_pow_eq_zero (F := twist F M) _ (by rwa [support_twist hM])
  have hk : a ^ m ∈ Module.annihilator R (coh (twist F M) i) :=
    Module.mem_annihilator.2 fun x => (cohOn.toH' _ _ _).injective (by
      rw [cohOn.toH'_smul, map_pow, hm, Functor.map_zero, map_zero, SiteCoh.map_zero_apply])
  have := isFiniteLength_iff_isNoetherian_isArtinian.1
    (isFiniteLength_quotient_span_singleton R (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m ha)))
  have : IsArtinian R (R ⧸ Module.annihilator R (coh (twist F M) i)) :=
    have := this.2
    isArtinian_of_surjective _ (Submodule.factor ((Ideal.span_singleton_le_iff_mem _).2 hk))
      (Submodule.factor_surjective _)
  have : IsArtinianRing (R ⧸ Module.annihilator R (coh (twist F M) i)) := isArtinian_of_tower R this
  exact Module.length_ne_top_iff.2 isFiniteLength_of_isArtinianRing_annihilator
end GlobalTheory.Vert
