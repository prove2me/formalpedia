-- Prove2me | solution 1 for BookProof.YangMillsAbelianEsa.ymAbelian_eq_fqOp
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T17:56:59.21493+00:00
-- url     : https://prove2.me/submissions/61af81dc-8b24-4efe-acb6-b7b50ce4b192

-- Generated from ChapterYangMillsAbelianEsa.lean — theorem BookProof.YangMillsAbelianEsa.ymAbelian_eq_fqOp
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Mathlib
import Theorems.hex_d7.hex_6b.Thm_BookProof_YangMillsAbelianEsa_sum_ymMagVec_X
import Theorems.hex_e7.hex_a0.Thm_BookProof_NavierStokesFlow_DifferentialL2_mulXPoly_apply
import Theorems.hex_f9.hex_23.Thm_BookProof_YangMillsAbelianEsa_gramWeyl_eq
import Theorems.hex_8f.hex_ca.Thm_BookProof_YangMillsAbelianEsa_sum_ymMomVec_mom
import Theorems.hex_cd.hex_b4.Thm_BookProof_HermiteRelative_momPoly_eq_ymMomOp
import Theorems.hex_63.hex_d8.Thm_BookProof_YangMillsAbelianEsa_pgLp_eq_pgMap
import Theorems.hex_b6.hex_ef.Thm_BookProof_YangMillsAbelianEsa_coreRepPoly_equiv
import Theorems.hex_4a.hex_05.Thm_BookProof_YangMillsHermite_ymHamiltonian_apply
import Theorems.hex_7f.hex_8f.Thm_BookProof_YangMillsHermite_CoreRep_op_apply
import Theorems.hex_2e.hex_08.Thm_BookProof_YangMillsHermite_CoreRep_coe_op
import Theorems.hex_dc.hex_09.Thm_BookProof_NavierStokesFlow_DifferentialL2_coreOp_coe
import Definitions.hex_55.hex_56.Def_ChapterYangMillsAbelianEsa
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.ChapterF7
open BookProof.FullQuadratic
open BookProof.HermiteProductCore
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.YangMillsFriedrichs
open BookProof.YangMillsHermite
open BookProof.YangMillsAbelianEsa



open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.YangMillsHermite
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.FullQuadratic
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent
open BookProof.HashimotoShiftInvert BookProof.HermiteGalerkin BookProof.YangMillsFriedrichs

noncomputable section
theorem ym_apply_aux (p : MvPolynomial (Fin 99) ℂ) :
    ymAbelianPoly p
      = ((1 / 2 : ℝ) : ℂ)
        • ((∑ m : Fin 24,
              BookProof.YangMillsHermite.momOp (ymMomIdx m) (BookProof.YangMillsHermite.momOp (ymMomIdx m) p))
            + ∑ m : Fin 24, mulOp (magPoly 0 (decodeSpace m) (decodeColor m))
                (mulOp (magPoly 0 (decodeSpace m) (decodeColor m)) p)) := by
  simp only [ymAbelianPoly, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.comp_apply]

theorem ym_magX_aux (m : Fin 24) :
    ∑ n : Fin 99, ((ymMagVec m n : ℝ) : ℂ) • mulXPoly (d := 99) n
      = mulOp (magPoly 0 (decodeSpace m) (decodeColor m)) := by
  refine LinearMap.ext fun q => ?_
  rw [← BookProof.YangMillsAbelianEsa.sum_ymMagVec_X m]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, BookProof.NavierStokesFlow.DifferentialL2.mulXPoly_apply,
    BookProof.YangMillsHermite.mulOp, LinearMap.mulLeft_apply, Finset.sum_mul, smul_mul_assoc]

open BookProof BookProof.YangMillsAbelianEsa in
theorem ym_eqfq_aux : ymAbelianPoly = fqPoly ymFqP ymFqQ 0 0 0 := by 
  refine LinearMap.ext fun p => ?_
  have hfo : foPoly (d := 99) 0 0 p = 0 := by simp [foPoly]
  have hP := BookProof.YangMillsAbelianEsa.gramWeyl_eq ymMomVec (fun i => momPoly (d := 99) i) p
  have hQ := BookProof.YangMillsAbelianEsa.gramWeyl_eq ymMagVec (fun i => mulXPoly (d := 99) i) p
  have hfq : fqPoly ymFqP ymFqQ 0 0 0 p
      = (∑ i : Fin 99, ∑ j : Fin 99,
          ((ymFqP i j : ℝ) : ℂ) • weylProd (momPoly i) (momPoly j) p)
        + ∑ i : Fin 99, ∑ j : Fin 99,
            ((ymFqQ i j : ℝ) : ℂ) • weylProd (mulXPoly i) (mulXPoly j) p := by
    rw [fqPoly, fqQuadPoly]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Pi.zero_apply,
      Complex.ofReal_zero, zero_smul, add_zero, hfo]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
  rw [hfq]
  simp only [ymFqP, ymFqQ] at hP hQ ⊢
  rw [hP, hQ, ym_apply_aux, smul_add]
  simp only [BookProof.YangMillsAbelianEsa.sum_ymMomVec_mom, ym_magX_aux]
  simp only [BookProof.HermiteRelative.momPoly_eq_ymMomOp]

theorem ym_pglp_aux (p : MvPolynomial (Fin 99) ℂ) :
    pgLp (ymAbelianPoly p)
      = ((1 / 2 : ℝ) : ℂ)
        • ((∑ m : Fin 24, pgLp (BookProof.YangMillsHermite.momOp (ymMomIdx m)
              (BookProof.YangMillsHermite.momOp (ymMomIdx m) p)))
            + ∑ m : Fin 24, pgLp (mulOp (magPoly 0 (decodeSpace m) (decodeColor m))
                (mulOp (magPoly 0 (decodeSpace m) (decodeColor m)) p))) := by
  rw [ym_apply_aux]
  simp only [BookProof.YangMillsAbelianEsa.pgLp_eq_pgMap, map_smul, map_add, map_sum]

open BookProof BookProof.YangMillsAbelianEsa in
theorem solution :
    ymHamiltonian (coreRepPoly 99) 0 = fqOp ymFqP ymFqQ 0 0 0 := by 
  refine LinearMap.ext fun x => ?_
  obtain ⟨p, rfl⟩ := (coreEquiv (d := 99)).surjective x
  have hx : (coreRepPoly 99).equiv.symm (coreEquiv p) = p := by
    rw [← BookProof.YangMillsAbelianEsa.coreRepPoly_equiv p, LinearEquiv.symm_apply_apply]
  have hmom : ∀ m : Fin 24,
      ((piOps (coreRepPoly 99) m (piOps (coreRepPoly 99) m (coreEquiv p)) : polyGaussCore (d := 99)) : L2d 99)
        = pgLp (YangMillsHermite.momOp (ymMomIdx m) (YangMillsHermite.momOp (ymMomIdx m) p)) := by
    intro m
    rw [piOps, BookProof.YangMillsHermite.CoreRep.coe_op, BookProof.YangMillsHermite.CoreRep.op_apply,
      LinearEquiv.symm_apply_apply, hx]
    rfl
  have hmag : ∀ m : Fin 24,
      ((magOps (coreRepPoly 99) 0 m (magOps (coreRepPoly 99) 0 m (coreEquiv p)) : polyGaussCore (d := 99)) : L2d 99)
        = pgLp (mulOp (magPoly 0 (decodeSpace m) (decodeColor m))
            (mulOp (magPoly 0 (decodeSpace m) (decodeColor m)) p)) := by
    intro m
    rw [magOps, BookProof.YangMillsHermite.CoreRep.coe_op, BookProof.YangMillsHermite.CoreRep.op_apply,
      LinearEquiv.symm_apply_apply, hx]
  rw [BookProof.YangMillsHermite.ymHamiltonian_apply]
  simp only [hmom, hmag]
  rw [fqOp, LinearMap.comp_apply, Submodule.subtype_apply, BookProof.NavierStokesFlow.DifferentialL2.coreOp_coe,
    ← ym_eqfq_aux, ym_pglp_aux]
