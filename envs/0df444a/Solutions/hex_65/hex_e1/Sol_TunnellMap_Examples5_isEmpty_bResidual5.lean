-- Prove2me | solution 1 for TunnellMap.Examples5.isEmpty_bResidual5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:11:48.225343+00:00
-- url     : https://prove2.me/submissions/62f74725-30da-479f-9588-7d1b85076c8b

import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_e3.hex_8d.Def_TunnellMap_Examples5

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples5
namespace TunnellMap.Examples5
theorem _root_.solution : IsEmpty (BResidual 5) :=
  ⟨fun s => isEmpty_bRep5.elim ⟨s.1.1, s.1.2.1⟩⟩
end TunnellMap.Examples5
