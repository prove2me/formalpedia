-- Prove2me | solution 1 for UpperTheory.V.Cj.S.hasCap_oneFn
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:05:01.946541+00:00
-- url     : https://prove2.me/submissions/1c5f611f-9a5c-4263-8b38-6543b3e2da84

import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_69.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_HasCapOneFn
import Theorems.hex_a5.hex_92.Thm_GlobalTheory_CuspRep_cap_highest
import Theorems.hex_1f.hex_d8.Thm_GlobalTheory_CuspRep_lieS_apply
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open scoped ContDiff
namespace GlobalTheory.CuspRep
variable (E : Type) [Field E] [NumberField E]
variable [IsTotallyComplex E]
variable {E} {a : ℕ}
omit [IsTotallyComplex E]
end GlobalTheory.CuspRep
end
end
section
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open scoped ContDiff
namespace GlobalTheory.CuspRep
variable (E : Type) [Field E] [NumberField E]
variable [IsTotallyComplex E]
variable {E} {a : ℕ}
omit [IsTotallyComplex E]
end GlobalTheory.CuspRep
end
end
section
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open scoped ContDiff
namespace GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.CuspRep
end
end
section
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open scoped ContDiff
namespace GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.CuspRep
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.LFun
open UpperTheory UpperTheory.V UpperTheory.V.Cj UpperTheory.V.Cj.S
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]
theorem solution : HasCap (oneFn E a) fun _ => Finset.univ.val.map fun k : Fin a => ((a : ℂ) - 1) / 2 - (k : ℕ) := by
  exact fun t => ⟨by simp, fun u => by rw [cap_oneFn, Multiset.map_map]; rfl⟩
