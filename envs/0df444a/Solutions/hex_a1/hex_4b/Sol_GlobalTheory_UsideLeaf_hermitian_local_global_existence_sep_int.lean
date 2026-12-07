-- Prove2me | solution 1 for GlobalTheory.UsideLeaf.hermitian_local_global_existence.sep_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:16:24.495939+00:00
-- url     : https://prove2.me/submissions/712134a4-4bef-44c8-99da-db68526a34de

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_7a.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_LatticeStep
import Definitions.hex_f6.hex_73.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_NormStep
import Definitions.hex_69.hex_84.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_HermitianLocalGlobalExistence
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_35.hex_3a.Thm_GlobalTheory_UTr_IsCyc_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.UsideLeaf GlobalTheory.UsideLeaf.hermitian_local_global_existence
namespace GlobalTheory.UsideLeaf.hermitian_local_global_existence
theorem _root_.solution {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))] {n : ℕ} (γ : Matrix (Fin n) (Fin n) K)
    (hγ : ∀ i j, γ i j ∈ intL K) (A B : K[X]) (hA : ∀ i, A.coeff i ∈ intL K) (hB : ∀ i, B.coeff i ∈ intL K)
    (hAB : A * γ.charpoly + B * derivative γ.charpoly = 1) :
    ∃ Q₀ : (intL K)[X], γ.charpoly = Q₀.map (intL K).subtype ∧ Q₀.Separable := by
  let γO : Matrix (Fin n) (Fin n) (intL K) := fun i j => ⟨γ i j, hγ i j⟩
  have hγO : γO.map (intL K).subtype = γ := by ext i j; rfl
  have hlift : ∀ C : K[X], (∀ i, C.coeff i ∈ intL K) → ∃ CO : (intL K)[X], CO.map (intL K).subtype = C := by
    intro C hC
    have : C ∈ Polynomial.lifts (intL K).subtype :=
      (Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, hC i⟩, rfl⟩
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  obtain ⟨AO, hAO⟩ := hlift A hA
  obtain ⟨BO, hBO⟩ := hlift B hB
  refine ⟨γO.charpoly, by rw [← Matrix.charpoly_map, hγO], ?_⟩
  refine ⟨AO, BO, Polynomial.map_injective (intL K).subtype Subtype.val_injective ?_⟩
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map, hAO, hBO,
    ← Matrix.charpoly_map, hγO, hAB, Polynomial.map_one]
end GlobalTheory.UsideLeaf.hermitian_local_global_existence
