-- Prove2me | solution 2 for QEC.Coding.HighDimensionalExpander.SphericalHecke.mem_kFixedSubmodule_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:35:15.706485+00:00
-- url     : https://prove2.me/submissions/ffc736b1-6d27-4f8e-91c7-02a81ece62cb

import Definitions.hex_98.hex_44.Def_QEC_Coding_HighDimensionalExpander_Hecke_SphericalHeckeAlgebra
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible
import Definitions.hex_cf.hex_cd.Def_QEC_Coding_HighDimensionalExpander_Hecke_SphericalRepresentation
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.SphericalHecke
open MeasureTheory
open scoped ComplexConjugate MatrixGroups LocalTopology
universe u v
theorem solution
    {k : Type u} [Field k] [Finite k] {d : ℕ}
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ (HeckeGroup k d) V) (v : V) :
    v ∈ kFixedSubmodule rho ↔
      ∀ h : maximalCompact k d, rho h v = v := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
