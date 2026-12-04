-- Prove2me | solution 1 for GlobalTheory.Pst.weilD_monD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:41:36.271157+00:00
-- url     : https://prove2.me/submissions/dc2b470e-9f17-42a9-9311-757392b002ee

import Mathlib
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
import Definitions.hex_00.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrobeniusSemisimplification
import Definitions.hex_10.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNilpotentZpowSubOne
import Definitions.hex_23.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanMkQOneTmul
import Definitions.hex_df.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalLetter
import Theorems.hex_58.hex_d9.Thm_GlobalTheory_Pst_normV_eq_pow
import Theorems.hex_a0.hex_87.Thm_GlobalTheory_Pst_Induces_mem_placesOver
import Theorems.hex_2f.hex_b5.Thm_GlobalTheory_Pst_monD_phiU_zpow
import Theorems.hex_fb.hex_fb.Thm_GlobalTheory_Pst_weilD_apply
import Theorems.hex_65.hex_39.Thm_GlobalTheory_Pst_monD_actD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable (Bw : LocBridge l E Ω (Dec (F := E) A) O)
variable {Bw}
variable (Bw) (h : IsPlaceOver A w)
variable {Bw h} [IsAlgClosure E Ω]
variable (P : LocPrime l) {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
variable (Bw h) (ρ : Representation LL ↥(GK Bw.Kw) V) [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ)]
namespace GlobalTheory.Pst
theorem _root_.solution (hj : Induces Bw) (σ : ↥(Weil h)) : weilD Bw h P ρ σ * monD P ρ =
    ((normV w : ℕ) : LL) ^ deg σ • (monD P ρ * weilD Bw h P ρ σ) := by
  have : CharZero LL := charZero_of_injective_algebraMap (algebraMap ℚ_[l] LL).injective
  have hl : (l : LL) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero
  rw [weilD_apply, ← mul_assoc, monD_actD, mul_assoc, mul_assoc, monD_phiU_zpow, mul_smul_comm, smul_smul,
    normV_eq_pow (hj.mem_placesOver h), Nat.cast_pow, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hl, alpha,
    add_neg_cancel, zpow_zero, one_smul]
end GlobalTheory.Pst
