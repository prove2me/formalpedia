-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_image_fringe_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T10:58:45.546281+00:00
-- url     : https://prove2.me/submissions/cca19c75-202d-48ce-8dfa-a362b7cb44ab

import Definitions.hex_3d.hex_04.Def_DynApproxIdx_Main_NativeParseImage

open DynApproxIdx.Main DynApproxIdx.Main.NativeParseImage

theorem solution : NativeParseImage.Spec := by
  intro ops a D H top U rows xs done decs names s j i bo bn before after w side img hj ctl hi hb ha bandO bandN bo3 bn3 dis wo wn edges
  exact ⟨ctl,img.arena,hj,img.directory,img.sourceFloor,img.sourceCapacity,img.heapLimit,img.height,img.plane j hj,hi,hb,ha,
    img.extent,img.planeGap,img.upperBits j hj,img.bottomBits j hj,img.dictionary j hj,img.tree j hj,img.ready j hj,
    img.measured j hj,img.faithful j hj,bandO,bandN,bo3,bn3,dis,wo,wn,edges⟩
