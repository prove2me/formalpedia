-- Prove2me | solution 2 for DynApproxIdx.Main.native_faithful_patch_emission_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T14:50:56.873609+00:00
-- url     : https://prove2.me/submissions/7528ec1b-f7f6-4202-b6cf-6c2e05d2315b

import Definitions.hex_8b.hex_f4.Def_DynApproxIdx_Main_NativeFaithfulPatchEmissionRows
import Theorems.hex_12.hex_f0.Thm_DynApproxIdx_Main_native_faithful_run_patch_output
import Theorems.hex_80.hex_4f.Thm_DynApproxIdx_Main_native_faithful_half_patch_output

open DynApproxIdx.Main
open DynApproxIdx.Main.NativePatchEmission
open DynApproxIdx.Main.NativeNumericFormation (Pass items)
open DynApproxIdx.Main.NativeRunBoundaries (expanded narrow)
open DynApproxIdx.Main.NativeReplacementTree (namedRows entry)
open DynApproxIdx.Main.NativeFaithfulEntries (leafOK)
open DynApproxIdx.Main.NumericParsePass (spells pack)

theorem solution : NativeFaithfulPatchEmissionRows.Spec := by
  intro mode S a b xs t L ss left right L' side width hmodel hL hL' hpre hspell hleft hright hsideCond hmodelOut hspellOut hwidth hflag r hr
  cases mode with
  | runs =>
      have hh := native_faithful_run_patch_output a b xs t L ss left right L' side width
        hL hL' hpre hspell hleft hright hmodelOut hspellOut hwidth (by
          intro i hi
          simpa [op, NativeParseInfo.flag] using hflag i hi) r (by simpa [logical, NativeNumericFormation.items] using hr)
      simpa [op, logical, NativeNumericFormation.items] using hh
  | pairs =>
      have hside' : ∀ i z, L[i]? = some z → (side i = true ↔ z ∈ S) := hsideCond rfl
      have hh := native_faithful_half_patch_output (FragmentPass.half S) S a b xs t L ss left right L' side width
        rfl hL hL' hpre hspell hleft hright hside' hmodelOut hspellOut hwidth
        (by intro i hi; simpa [op] using hflag i hi) r (by simpa [logical, NativeNumericFormation.items] using hr)
      simpa [op, logical, NativeNumericFormation.items] using hh
