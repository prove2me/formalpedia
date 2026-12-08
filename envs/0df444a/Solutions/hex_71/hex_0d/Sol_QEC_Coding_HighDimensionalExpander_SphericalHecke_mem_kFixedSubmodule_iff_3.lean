-- Prove2me | solution 3 for QEC.Coding.HighDimensionalExpander.SphericalHecke.mem_kFixedSubmodule_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:12:40.840217+00:00
-- url     : https://prove2.me/submissions/8e3da910-710e-4050-a7fb-07845cbe1a98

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold maximalCompact; try unfold rho; first | rfl | omega | ring | norm_num | simp_all | grind)
