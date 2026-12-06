-- Prove2me | solution 1 for GlobalTheory.StringDecomp.part_poly
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:24:34.881577+00:00
-- url     : https://prove2.me/submissions/285d7b77-eaab-4061-aea7-1a7f371cb4af

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDense
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
import Theorems.hex_8c.hex_7c.Thm_GlobalTheory_StringDecomp_fold_poly
import Theorems.hex_f5.hex_82.Thm_GlobalTheory_StringDecomp_spehLoc_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
theorem solution (i : N.Loc) (w : PlE H) (hl : w ∉ placesOver H.E (N.l i)) (B : ValuationSubring N.Om)
    (σ : G H.E N.Om) (hB : IsPlaceOver (F := H.E) B w) (hσ : IsFrob (F := H.E) B (normV w) σ)
    (p : Part A.CG) (ρ : G H.E N.Om →* GL (Fin p.a) (Qbar (N.l i))) (s0 : ℝ)
    (hcρ : Continuous fun g => ((ρ g : GL _ _) : Matrix (Fin p.a) (Fin p.a) (Qbar (N.l i))))
    (hρ : A.wdOf i ρ w = A.lpTw (A.locG p.π w) (((p.d : ℝ) - 1) / 2 + s0)) (u : Qbar (N.l i))
    (hu : (A.iotaQC i).toRingHom u = (((normV w : ℕ) : ℂ))⁻¹) (hun : A.unr (spehLoc N A p w)) :
    (∏ j ∈ Finset.range p.d, ((ρ σ : GL _ _) : Matrix (Fin p.a) (Fin p.a) (Qbar (N.l i))).charpoly.scaleRoots
        (u ^ j)).map (A.iotaQC i).toRingHom =
      ((A.frobEig (A.lpTw (spehLoc N A p w) s0)).map fun α => X - C α).prod := by
  rw [spehLoc_eq] at hun ⊢
  rw [Finset.prod_eq_multiset_prod, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe, Multiset.prod_coe]
  exact fold_poly i w hl B σ hB hσ ρ _ p.d s0 hcρ hρ u hu (List.range p.d) hun
