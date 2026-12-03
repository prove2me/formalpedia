-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_proof_31e0f1f8230c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:46:40.039926+00:00
-- url     : https://prove2.me/submissions/431bdc20-fbb6-4dd0-9099-8e49c9b2b4f5

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_7c.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PSupMonomial
import Theorems.hex_69.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_le_a7eb9c4124de
import Theorems.hex_9d.hex_08.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_exists_eq_8522fda94fce
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_bd.hex_99.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_mk_1175db4b37a3
import Theorems.hex_33.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_evalFibre_tmul_09474289dc0e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry NumberField TensorProduct GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme
namespace GroundTheory.Heights₂.Heights.SectionsLatticeFS
namespace SupMonomial
theorem _root_.solution (h : FSValue.Statement.{0}) : SupMonomial.Statement := by
  intro K _ _ N σ a
  have hval : ∀ x : (self (𝓞 K) N).complexPoints (intEmb σ),
      fsFibreNorm a.degree (intEmb σ) x ((self (𝓞 K) N).evalFibre (twistN (𝓞 K) N a.degree) σ x
        ((1 : ComplexAt σ) ⊗ₜ[𝓞 K] polySection (monomial_mem_grading (A := 𝓞 K) a rfl))) =
      CP.fsNormPoly a.degree (MvPolynomial.monomial a (1 : ℂ)) x.1 := by
    intro x
    rw [evalFibre_tmul, map_one, one_smul, h, MvPolynomial.map_monomial, map_one]
  have hle : ∀ y : CP N, CP.fsNormPoly a.degree (MvPolynomial.monomial a (1 : ℂ)) y ≤
      √((∏ i, ((a i : ℝ) ^ a i)) / (a.degree : ℝ) ^ a.degree) :=
    fun y => SupMonomial.le a y.rep y.rep_nonzero
  obtain ⟨v, hv, hveq⟩ := SupMonomial.exists_eq a
  let x₀ : (self (𝓞 K) N).complexPoints (intEmb σ) := selfPoint (intEmb σ) (Projectivization.mk ℂ v hv)
  have : Nonempty ((self (𝓞 K) N).complexPoints (intEmb σ)) := ⟨x₀⟩
  simp only [fsSupNorm, hval]
  refine le_antisymm (ciSup_le fun x => hle x.1)
    (le_ciSup_of_le ⟨√((∏ i, ((a i : ℝ) ^ a i)) / (a.degree : ℝ) ^ a.degree), ?_⟩ x₀ (le_of_eq ?_))
  · rintro _ ⟨x, rfl⟩
    exact hle x.1
  · rw [← hveq]
    exact (CP.fsNormPoly_mk (MvPolynomial.isHomogeneous_monomial 1 rfl) v hv).symm
end SupMonomial
end GroundTheory.Heights₂.Heights.SectionsLatticeFS
