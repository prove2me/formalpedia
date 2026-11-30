-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists.finrank_lie_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:21:31.283525+00:00
-- url     : https://prove2.me/submissions/70761ebc-f0d8-4a1b-a8c1-e43e0d1a8bee

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_0b.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValFam
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundleStatement
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_b7.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_VectorsAtComplexPoint
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_87.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRank
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsActionStatement
import Definitions.hex_d0.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointCmEigenFrame
import Theorems.hex_f8.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_basis_tr
import Theorems.hex_5f.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_exists_chart
import Theorems.hex_50.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_exists_lift
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.Rep
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Rep GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists
open GlobalTheory.CompanionTheory.Ar.LieTangent GlobalTheory.CompanionTheory.Ar.Flat.EigVb
namespace GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists
theorem _root_.solution {X : Scheme.{0}} (G : Over X) [GrpObj G] [IsCommMonObj G] [Smooth G.hom] {Ω F : Type} [Field Ω]
    [Field F] (ξ : Sp Ω ⟶ X) (z : Sp F ⟶ X) (h : genPt ξ ⤳ centre z) {V ER : Type} [AddCommGroup V] [Module Ω V]
    [AddCommGroup ER] [Module F ER] (M : LieModel G ξ V) (MR : LieModel G z ER) :
    Module.finrank F ER = Module.finrank Ω V := by
  obtain ⟨R, _, x, hx, F', _, _, MC, n, bas, hp⟩ := LieVB.exists_chart G (centre z)
  obtain ⟨a, ha⟩ := LieVB.exists_lift x z hp
  have hgen : genPt ξ ∈ x.opensRange := h.mem_open x.opensRange.isOpen hp
  obtain ⟨φ, hφ⟩ := LieVB.exists_lift x ξ hgen
  obtain ⟨_, B, -, -⟩ := LieVB.basis_tr a x z ha MC MR bas
  obtain ⟨_, B', -, -⟩ := LieVB.basis_tr φ x ξ hφ MC M bas
  rw [Module.finrank_eq_card_basis B, Module.finrank_eq_card_basis B']
end GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists
