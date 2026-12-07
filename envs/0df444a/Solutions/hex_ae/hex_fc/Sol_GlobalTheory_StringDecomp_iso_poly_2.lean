-- Prove2me | solution 2 for GlobalTheory.StringDecomp.iso_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:09.967045+00:00
-- url     : https://prove2.me/submissions/0751daf8-1d85-4900-9bb5-e602e53e9545

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDense
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
import Theorems.hex_57.hex_fd.Thm_GlobalTheory_StringDecomp_part_poly
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_f0.hex_8a.Thm_GlobalTheory_BCGal_lpTw_lpZero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_25.hex_d6.Thm_GlobalTheory_WeilDeligne_WD_frobEig_zero
import Theorems.hex_42.hex_40.Thm_GlobalTheory_WeilDeligne_WD_unr_sum
import Theorems.hex_4e.hex_cd.Thm_GlobalTheory_WeilDeligne_WD_unr_tw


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
namespace GlobalTheory.StringDecomp
theorem _root_.solution (i : N.Loc) (w : PlE H) (hl : w ∉ placesOver H.E (N.l i)) (B : ValuationSubring N.Om)
    (σ : G H.E N.Om) (hB : IsPlaceOver (F := H.E) B w) (hσ : IsFrob (F := H.E) B (normV w) σ)
    (Rp : ∀ p : Part A.CG, G H.E N.Om →* GL (Fin p.a) (Qbar (N.l i))) (s0 : ℝ) (u : Qbar (N.l i))
    (hu : (A.iotaQC i).toRingHom u = (((normV w : ℕ) : ℂ))⁻¹) :
    ∀ L : List (Part A.CG),
      (∀ p ∈ L, Continuous fun g => ((Rp p g : GL _ _) : Matrix (Fin p.a) (Fin p.a) (Qbar (N.l i)))) →
      (∀ p ∈ L, A.wdOf i (Rp p) w = A.lpTw (A.locG p.π w) (((p.d : ℝ) - 1) / 2 + s0)) →
      A.unr (isoLoc N A L w) →
      ((L.map fun p => ∏ j ∈ Finset.range p.d,
          ((Rp p σ : GL _ _) : Matrix (Fin p.a) (Fin p.a) (Qbar (N.l i))).charpoly.scaleRoots (u ^ j)).prod).map
          (A.iotaQC i).toRingHom =
        ((A.frobEig (A.lpTw (isoLoc N A L w) s0)).map fun α => X - C α).prod
  | [], _, _, _ => by
    show _ = ((A.frobEig (A.lpTw (A.lpZero w) s0)).map fun α => X - C α).prod
    rw [List.map_nil, List.prod_nil, Polynomial.map_one, GlobalTheory.BCGal.lpTw_lpZero N A w s0, A.frobEig_zero,
      Multiset.map_zero, Multiset.prod_zero]
  | p :: L, hcR, hR, hun => by
    have hun' : A.unr (A.lpSum (spehLoc N A p w) (isoLoc N A L w)) := hun
    have h12 := (A.unr_sum _ _).1 hun'
    show _ = ((A.frobEig (A.lpTw (A.lpSum (spehLoc N A p w) (isoLoc N A L w)) s0)).map fun α => X - C α).prod
    rw [List.map_cons, List.prod_cons, Polynomial.map_mul, A.lpTw_sum,
      A.frobEig_sum _ _ ((A.unr_tw _ _).2 h12.1) ((A.unr_tw _ _).2 h12.2), Multiset.map_add, Multiset.prod_add,
      part_poly i w hl B σ hB hσ p (Rp p) s0 (hcR p List.mem_cons_self) (hR p List.mem_cons_self) u hu h12.1,
      solution i w hl B σ hB hσ Rp s0 u hu L (fun q hq => hcR q (List.mem_cons_of_mem _ hq))
        (fun q hq => hR q (List.mem_cons_of_mem _ hq)) h12.2]
end GlobalTheory.StringDecomp
