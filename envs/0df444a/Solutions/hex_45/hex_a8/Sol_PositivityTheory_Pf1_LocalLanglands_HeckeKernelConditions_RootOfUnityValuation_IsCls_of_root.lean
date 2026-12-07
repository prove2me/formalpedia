-- Prove2me | solution 1 for PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation.IsCls.of_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:11.145696+00:00
-- url     : https://prove2.me/submissions/f3799053-2163-48e5-8788-335d0b3b1feb

import Definitions.hex_20.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCond
import Definitions.hex_43.hex_a5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondGlob
import Definitions.hex_0c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_HasExponentMulOfIsUnram
import Definitions.hex_c5.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_LaurentMonomialEqOneOfCircle
import Definitions.hex_53.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondTwCircleOfRootsOfUnity
import Definitions.hex_78.hex_40.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ExistsPowEqOneOfValuationEqOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions
open PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation
namespace PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation
namespace IsCls
theorem _root_.solution {d : ℤ} {a b : ℂˣ} {μ : ℂ} (ha : IsCls d a μ) (hab : IsRoot (a * b⁻¹)) : IsCls d b μ := by
  obtain ⟨q, hq, h1⟩ := ha
  obtain ⟨n, hn, h2⟩ := hab
  have hab' : a ^ n = b ^ n := by rw [mul_pow, inv_pow, mul_inv_eq_one] at h2; exact h2
  refine ⟨q * n, Nat.mul_pos hq hn, ?_⟩
  rw [pow_mul, h1, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
    show (q : ℤ) * d * (n : ℤ) = (n : ℤ) * ((q : ℤ) * d) by ring, zpow_mul, zpow_natCast, hab', ← zpow_natCast,
    ← zpow_mul, show ((q * n : ℕ) : ℤ) * d = (n : ℤ) * ((q : ℤ) * d) by push_cast; ring]
end IsCls
end PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation
