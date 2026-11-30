-- Prove2me | solution 1 for NUS.MinimalNUS.finrank_colLat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:35:32.15105+00:00
-- url     : https://prove2.me/submissions/8a6797ab-c6ac-414b-af5d-d038157fcca6

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Theorems.hex_62.hex_cc.Thm_NUS_castZQ_injective
import Theorems.hex_e1.hex_52.Thm_NUS_MinimalNUS_finrank_span_rhoQ
import Theorems.hex_ec.hex_2f.Thm_NUS_NearUni_comp


set_option autoImplicit false
open NUS
open Finset Matrix
namespace NUS
namespace MinimalNUS
theorem _root_.solution {p n : ℕ} (S : MinimalNUS p n)
    (P : S.Pairing) : Module.finrank ℤ (S.colLat P) = n - 1 := by
  classical
  let f := (castZQ (n := n)).domRestrict (S.colLat P)
  have hf : Function.Injective f := castZQ_injective.comp Subtype.val_injective
  have hrange : f.range = Submodule.span ℤ (Set.range (S.rhoQ P)) := by
    rw [LinearMap.range_domRestrict, MinimalNUS.colLat, Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨y, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨S.rho P t, ⟨t, rfl⟩, rfl⟩
  have heq := LinearEquiv.finrank_eq (LinearEquiv.ofInjective f hf)
  rw [hrange] at heq
  letI : Module.Finite ℤ (Submodule.span ℤ (Set.range (S.rhoQ P))) :=
    Module.Finite.span_of_finite ℤ (Set.finite_range _)
  calc
    Module.finrank ℤ (S.colLat P) =
        Module.finrank ℤ (Submodule.span ℤ (Set.range (S.rhoQ P))) := heq
    _ = Module.finrank ℚ (Submodule.span ℚ (Set.range (S.rhoQ P))) :=
      (Submodule.finrank_span_eq_finrank_span ℤ ℚ _).symm
    _ = n - 1 := S.finrank_span_rhoQ P
end MinimalNUS
end NUS
