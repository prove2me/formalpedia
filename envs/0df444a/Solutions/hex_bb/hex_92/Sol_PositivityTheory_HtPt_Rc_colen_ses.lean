-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.colen_ses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:53:12.804826+00:00
-- url     : https://prove2.me/submissions/15a0ef9a-b6df-4701-8b65-d2d1c46dedda

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_b8.hex_50.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RangeSubtypeEq
import Theorems.hex_c1.hex_4e.Thm_PositivityTheory_HtPt_Rc_map_res_eq
import Theorems.hex_67.hex_67.Thm_PositivityTheory_HtPt_Rc_comap_quo_eq
import Theorems.hex_0e.hex_84.Thm_PositivityTheory_HtPt_Rc_exists_subEquiv
import Theorems.hex_d9.hex_f3.Thm_PositivityTheory_HtPt_Rc_exists_quoEquiv
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_09.hex_4a.Thm_ReciprocityTheory_PGsh_Up_hasColen_map
import Theorems.hex_cc.hex_57.Thm_ReciprocityTheory_PGsh_Up_map_pbE_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
variable {X N Q : Type} [AddCommGroup X] [AddCommGroup N] [AddCommGroup Q]
variable {v : Valuation C NNReal}
namespace PositivityTheory.HtPt.Rc
theorem _root_.solution [IsAlgClosed C] [CharZero C] (hv : v.Integers R) [Fintype N] [DecidableEq N]
    [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q]
    (AA : HopfOrder (C := C) R N) (ι : X →+ N) (hι : Function.Injective ι)
    (ψ : N →+ Q) (hψ : Function.Surjective ψ) (hex : ι.range = ψ.ker) (c cQ cK : NNReal)
    (hc : HasColen R v AA.carrier c)
    (hQ : HasColen R v (AA.carrier.comap (LinearMap.funLeft R C ψ)) cQ)
    (hK : HasColen R v (AA.carrier.map (LinearMap.funLeft R C ι)) cK) :
    c = cQ ^ Fintype.card X * cK ^ Fintype.card Q := by
  classical
  obtain ⟨K, hKd⟩ : ∃ K, ι.range = K := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := exists_subEquiv ι hι K hKd
  obtain ⟨e', he'⟩ := exists_quoEquiv ψ hψ K (hKd ▸ hex)
  have : Fintype (N ⧸ K) := Fintype.ofFinite _
  obtain ⟨-, -, h3iii, -⟩ := ReciprocityTheory.PGsh.L2.h3 C R inferInstance inferInstance v hv N K AA
  rw [map_res_eq _ ι _ e he] at hK
  rw [comap_quo_eq _ ψ _ e' he'] at hQ
  have hK' := hasColen_map v e.symm _ _ hK
  have hQ' := hasColen_map v e'.symm _ _ hQ
  rw [map_pbE_symm] at hK' hQ'
  rw [Fintype.card_congr e.toEquiv, Fintype.card_congr e'.toEquiv]
  exact h3iii c cQ cK hc hQ' hK'
end PositivityTheory.HtPt.Rc
