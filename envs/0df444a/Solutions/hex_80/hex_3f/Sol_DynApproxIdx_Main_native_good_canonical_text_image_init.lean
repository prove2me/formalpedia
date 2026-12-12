-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_canonical_text_image_init
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T11:02:18.91664+00:00
-- url     : https://prove2.me/submissions/13aa2ddc-902d-4bf7-8962-24ec12fceb78

import Definitions.hex_1b.hex_49.Def_DynApproxIdx_Main_NativeGoodCanonicalTextImage
import Theorems.hex_0d.hex_58.Thm_DynApproxIdx_Main_native_good_text_image_init

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodCanonicalTextImage DynApproxIdx.Main.NativeGoodTextImage

theorem solution : NativeGoodCanonicalTextImage.InitSpec := by
  intro w sc M X E N C b power k scale R B jobs ops z U H initialized zeroMem modes hB hU hJobs hHeap hH hFirst hSpace coins
  have image : NativeGoodTextImage.Image w sc M X E N C FixedScaleController.directory H U ops
      (NativeParseLevelsInit.arenas R B jobs U H) [] [] 0 z.mem :=
    native_good_text_image_init w sc M X E N C b power k scale R B jobs ops z
      initialized zeroMem modes hB hU hJobs hHeap hH hFirst hSpace coins
  rcases image with ⟨paired, top, rows, xs, dones, decs, names, parsed, high, represents⟩
  exact ⟨paired, top, rows, xs, dones, decs, names, parsed, high, represents, Or.inl rfl⟩
