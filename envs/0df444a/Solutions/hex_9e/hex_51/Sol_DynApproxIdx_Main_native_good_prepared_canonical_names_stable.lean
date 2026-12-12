-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_canonical_names_stable
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T10:42:45.510232+00:00
-- url     : https://prove2.me/submissions/e2f278cb-7836-439e-8ccc-9cbb9649412f

import Definitions.hex_a3.hex_ca.Def_DynApproxIdx_Main_NativeGoodPreparedCanonicalNamesStable

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedCanonicalNamesStable
open DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory
open DynApproxIdx.Main.OrderedNameTable

theorem solution : NativeGoodPreparedCanonicalNamesStable.Spec := by
  intro R B top wb bo bn row rb i t L e T s u d words L' prepared x hx
  have hp : L <+: L' := prepared.entered.extendsNames
  rw [← List.prefix_iff_eq_append.mp hp, List.idxOf_append]
  simp [hx]
