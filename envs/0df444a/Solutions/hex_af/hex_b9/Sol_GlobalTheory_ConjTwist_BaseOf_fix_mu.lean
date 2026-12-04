-- Prove2me | solution 1 for GlobalTheory.ConjTwist.BaseOf.fix_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:11:59.394036+00:00
-- url     : https://prove2.me/submissions/cf0e3f63-8998-4e97-b502-f9a868a85be4

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_18.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaWeightArithmeticAtPlaceProof
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_12.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeCharSplitSupportedEqProdResidue
import Definitions.hex_82.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ToUnitsCompToCircle
import Theorems.hex_2e.hex_24.Thm_GlobalTheory_ConjTwist_BaseOf_muC_eq
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjTwist
open GlobalTheory.ExportSeries
open GlobalTheory.IndefiniteRowSideFullHecke.InfinityTypes (pS qS aP aM dShift)
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m)
variable {i}
variable {R}
open GlobalTheory.ConjTwist.BaseOf
variable {B : Base (Vc D i) (Wc D i)} (h : BaseOf R i B)
include h
namespace GlobalTheory.ConjTwist.BaseOf
theorem _root_.solution {t₀ : T0} (hL : R.toLevCh.Is t₀) (hB : B.Good) {τ : ℂ ≃+* ℂ}
    (hτ : ∀ PP ∈ R.Pg, ∀ u, τ ((R.chi ((i : ℕ) + 1) PP u : ℂˣ) : ℂ) = ((R.chi ((i : ℕ) + 1) PP u : ℂˣ) : ℂ)) :
    ∀ PP ∈ B.G.Pg, ∀ u, τ ((B.G.mu PP u : Circle) : ℂ) = ((B.G.mu PP u : Circle) : ℂ) := by
  intro PP hPP u
  have hg : PP ∈ R.Pg := h.Pg ▸ hPP
  have e : ((B.G.mu PP u : Circle) : ℂ) = ((R.chi ((i : ℕ) + 1) PP u⁻¹ : ℂˣ) : ℂ) := by
    rw [map_inv, ← MonoidHom.inv_apply, ← h.muC_eq hL hB hg]
    rfl
  rw [e, hτ PP hg]
end GlobalTheory.ConjTwist.BaseOf
