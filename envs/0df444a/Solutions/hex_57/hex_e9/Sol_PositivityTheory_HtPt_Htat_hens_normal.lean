-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.hens_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:09:13.161468+00:00
-- url     : https://prove2.me/submissions/08af9535-5d3b-4cfd-b973-f0c59b70f711

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
import Theorems.hex_ab.hex_c3.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_flat
import Theorems.hex_36.hex_5e.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_isDomain
import Theorems.hex_1a.hex_33.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_isIntegrallyClosed
import Theorems.hex_44.hex_1e.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_henselianLocalRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat
open Hens
namespace PositivityTheory.HtPt.Htat
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (P : Ideal R) [P.IsPrime], ∃ (R' : Type) (_ : CommRing R') (_ : IsDomain R') (_ : HenselianLocalRing R') (_ : Algebra R R'), IsIntegrallyClosed R' ∧ Module.Flat R R' ∧ (IsLocalRing.maximalIdeal R').comap (algebraMap R R') = P := by
  intro R _ _ _ P _
  have hs : Function.Surjective (etaleColimit.toK : etaleColimit R P.ResidueField →+* P.ResidueField) := by
    intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R ⧸ P) z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hb' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := P.ResidueField) hb
    have hk : ∀ c : R, algebraMap (R ⧸ P) P.ResidueField (Ideal.Quotient.mk P c) =
        etaleColimit.toK (algebraMap R (etaleColimit R P.ResidueField) c) := fun c => by
      rw [etaleColimit.toK_algebraMap]; rfl
    rw [hk] at hb'
    obtain ⟨t, ht⟩ := (etaleColimit.isUnit_of_toK_ne_zero hb').exists_right_inv
    refine ⟨algebraMap R _ a * t, ?_⟩
    have := congrArg etaleColimit.toK ht
    rw [map_mul, map_one] at this
    rw [hk, hk, map_mul, div_eq_mul_inv, eq_inv_of_mul_eq_one_right this]
  refine ⟨etaleColimit R P.ResidueField, inferInstance, etaleColimit.isDomain, etaleColimit.henselianLocalRing hs,
    inferInstance, etaleColimit.isIntegrallyClosed, etaleColimit.flat, ?_⟩
  ext r
  refine Iff.trans ?_ (Ideal.algebraMap_residueField_eq_zero (I := P) (x := r))
  rw [← etaleColimit.toK_algebraMap, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    etaleColimit.isUnit_iff_toK_ne_zero, not_not]
end PositivityTheory.HtPt.Htat
