-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts.nonempty_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:06:58.043652+00:00
-- url     : https://prove2.me/submissions/5515f6ad-5ae9-4dc1-9f22-56b7712d46fc

import Mathlib
import Definitions.hex_d5.hex_cf.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_AbelianAt
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_4e.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LatticeModelCharts
import Theorems.hex_6d.hex_37.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LatticeModelCharts_exists_smallField
import Theorems.hex_b9.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LatticeModelCharts_mk_padicComplex_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.DIV.Cons NumberField
open scoped PowerSeries Cardinal
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts
attribute [instance] OLam.cr OLam.dom OLam.dvr OLam.alg OLam.fin
variable {p : ℕ} [Fact p.Prime]
attribute [instance] DVRing.cr DVRing.dom DVRing.dvr DVRing.cpl
namespace GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts
theorem _root_.solution (p : ℕ) [Fact p.Prime] : Nonempty (Model.base (OLam.padic p)).Pt := by
  obtain ⟨F, e, he⟩ := exists_smallField (Formalism.MainNotions.DIV.Inh.cfPadic p) (mk_padicComplex_le p)
  let a : ℤ_[p] →+* PadicComplex p := (algebraMap ℚ_[p] (PadicComplex p)).comp PadicInt.Coe.ringHom
  have ha : ∀ x, ‖a x‖ ≤ 1 := fun x => by
    have : ‖a x‖ = ‖(x : ℚ_[p])‖ := norm_algebraMap' (PadicComplex p) (x : ℚ_[p])
    rw [this]; exact x.2
  let b : ℤ_[p] →+* F.toCF.C := (e.symm : (Formalism.MainNotions.DIV.Inh.cfPadic p).C →+* F.toCF.C).comp a
  have hb : ∀ x, b x ∈ OC F.toCF := fun x => by
    rw [mem_OC, ← he]
    exact (congrArg norm (e.apply_symm_apply (a x))).trans_le (ha x)
  refine ⟨⟨F, specMap (b.codRestrict (OC F.toCF) hb), fun h => ?_⟩⟩
  have h' : (b.codRestrict (OC F.toCF) hb) (p : ℤ_[p]) ∈ (⊥ : Ideal (OC F.toCF)) := h
  rw [map_natCast, Ideal.mem_bot] at h'
  exact (Fact.out : p.Prime).ne_zero (Nat.cast_eq_zero.1 h')
end GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts
