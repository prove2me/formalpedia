-- Prove2me | solution 1 for Gleason.coreLemma
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:36:12.714843+00:00
-- url     : https://prove2.me/submissions/ce1c3075-1fe2-4655-ab63-018ade9f415d

module
public import Definitions.hex_2b.hex_e6.Def_GleasonFinite_Gleason_Reduction
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Definitions.hex_27.hex_c1.Def_GleasonFinite_Gleason_Core
public import Theorems.hex_e8.hex_30.Thm_Gleason_frameFunction_regular_sphere


set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexOrder
open Gleason
namespace Gleason
theorem _root_.solution : CoreLemma := fun f _ hf h0 => frameFunction_regular_sphere f hf h0
end Gleason
