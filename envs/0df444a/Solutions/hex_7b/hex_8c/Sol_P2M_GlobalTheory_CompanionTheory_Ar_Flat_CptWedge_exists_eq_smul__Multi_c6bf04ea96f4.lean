-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_Flat_CptWedge_exists_eq_smul__Multi_c6bf04ea96f4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:55:08.039368+00:00
-- url     : https://prove2.me/submissions/c73653d7-0b83-4fbe-8713-2c82b6023a48

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_de.hex_78.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ImaginaryRootConj
import Definitions.hex_eb.hex_40.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_DivMemLineLat
import Definitions.hex_14.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundle
import Definitions.hex_48.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLatticeGenerator
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemSpanOfIotaMultiProportional
import Definitions.hex_20.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiChangeOfBasisDet
import Definitions.hex_4c.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagCmTypeLatticeComparison
import Theorems.hex_44.hex_c3.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame_wedge_eq_span__Multi_9bf8c640fe2d
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CptWedge
namespace GlobalTheory.CompanionTheory.Ar.Flat.CptWedge
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type}
    [AddCommGroup E] [Module Ω E] {L : Lat ξ E} {r : ℕ} {u : Fin r → E} {x : Cpt ξ} (hu : L.IsFrameAt u x)
    {a : ⋀[Ω]^r E} {α : Ω} (hα : α ≠ 0) (hw : L.wedge r x = Submodule.span (regAt ξ x) {α • a}) :
    ∃ γ : Ω, γ ≠ 0 ∧ a = γ • exteriorPower.ιMulti Ω r u := by
  obtain ⟨h1, h2⟩ := WedgeFrame.wedge_eq_span_ιMulti X Ω ξ E L r u x hu
  have h3 : exteriorPower.ιMulti Ω r u ∈ Submodule.span (regAt ξ x) {α • a} := by
    rw [← hw, h1]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h3
  have ht' : ((t : Ω) * α) • a = exteriorPower.ιMulti Ω r u := by
    rw [mul_smul]; exact ht
  have ht0 : (t : Ω) * α ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at ht'
    exact h2 ht'.symm
  exact ⟨((t : Ω) * α)⁻¹, inv_ne_zero ht0, by rw [← ht', smul_smul, inv_mul_cancel₀ ht0, one_smul]⟩
end GlobalTheory.CompanionTheory.Ar.Flat.CptWedge
