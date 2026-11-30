-- Prove2me | solution 1 for MoserTardos.Inst.idx_lt_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:01:45.950931+00:00
-- url     : https://prove2.me/submissions/a971db6d-90a1-4932-9dfb-afda7676e5ba

module
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
namespace MoserTardos.Inst
theorem _root_.solution {V : Finset (Fin n × ℕ)} {v : Fin n × ℕ} (hv : v ∈ V) (i : ι) :
    I.idx V v i < V.card := by
  unfold idx
  refine card_lt_card ((Finset.ssubset_iff_of_subset (filter_subset _ _)).2 ⟨v, hv, ?_⟩)
  simp
end MoserTardos.Inst
