-- Prove2me | solution 1 for Formalism.L2.DIV.colFam3_ok_restrict
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:02:32.280352+00:00
-- url     : https://prove2.me/submissions/f7c9ec27-4c64-4ace-9d3a-b046b5272d00

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Theorems.hex_fe.hex_01.Thm_Formalism_L2_Col_CSDRat_H_mem
import Theorems.hex_11.hex_f1.Thm_Formalism_L2_Col_GSD_Rat_posH
import Theorems.hex_d8.hex_a7.Thm_Formalism_L2_Col_GSD_toCSDOf_good
import Theorems.hex_c2.hex_65.Thm_Formalism_L2_Col_MtKCSD_rat
import Theorems.hex_cd.hex_57.Thm_Formalism_L2_Col_SplitOff_q_ne_zero
import Theorems.hex_f4.hex_2f.Thm_Formalism_L2_Col_blockOk_firstValA
import Theorems.hex_a6.hex_dc.Thm_Formalism_L2_Col_csd_hasRatBasis
import Theorems.hex_73.hex_41.Thm_Formalism_L2_Col_mtK_good
import Theorems.hex_3c.hex_08.Thm_Formalism_L2_Col_mtK_rat
import Theorems.hex_45.hex_a8.Thm_Formalism_L2_Col_unipotentActionClassSum_good
import Theorems.hex_5e.hex_bf.Thm_Formalism_L2_Col_unipotentActionClassSum_rational
import Theorems.hex_cf.hex_68.Thm_Formalism_L2_DIV_colFam_rows_ok
import Theorems.hex_31.hex_fc.Thm_Formalism_L2_DIV_column_family_ok_restrict_subtype
import Theorems.hex_10.hex_cd.Thm_Formalism_L2_DIV_heckeCSDAll_comm
import Theorems.hex_99.hex_35.Thm_Formalism_L2_DIV_heckeCSDI_comm_trRep
import Theorems.hex_f3.hex_a5.Thm_Formalism_L2_DIV_heckeCSDI_split
import Theorems.hex_2f.hex_c3.Thm_Formalism_L2_DIV_heckeCSD_comm
import Theorems.hex_ae.hex_7d.Thm_Formalism_L2_DIV_heckeCSD_comm_trRep
import Theorems.hex_c1.hex_26.Thm_Formalism_L2_DIV_heckeCSD_split
import Theorems.hex_d5.hex_1a.Thm_Formalism_L2_DIV_tupF_finite
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
section Rows
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
theorem MtKCSD_good (hX : X.Ok) (j : ℕ) (h : (mtKGSD W Ch sel mu j).Ok) : (MtKCSD W Ch sel mu j h).Good 1 :=
  (mtKGSD W Ch sel mu j).toCSDOf_good (mtK_good W Ch sel mu hX j) _
end Rows
end Formalism.L2.Col
end
end
section
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
section Inst
variable {X : Col.Fields} {Pr : Col.Primes X} {R : Ranks} (W : Col.Wts X Pr.Word R) (Ch : Col.Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
variable (hX : X.Ok) (v0 : InfinitePlace X.K) (TU : Finset (Tup X.F X.E X.K S))
  (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
  (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
theorem colFam_lifts_ok (commL : ∀ (j : Fin R.m) (τ : TupF TU), Col.HeckeComm (liftPts W Ch sel τ.1 (j.1 + 1)) S0)
    (splitL : ∀ (j : Fin R.m) (τ : TupF TU), Col.HeckeFieldsIn (liftPts W Ch sel τ.1 (j.1 + 1)) S0)
    (j : Fin R.m) (τ : TupF TU) :
    ((colFam W Ch sel hX v0 TU Xg S0 xiVal).L j τ).Ok 1 where
  good := Col.MtKCSD_good W Ch sel τ.1 hX (j.1 + 1) _
  hrat := Col.CSDRat.H_mem _ (Col.MtKCSD_rat W Ch sel τ.1 hX (j.1 + 1) _)
    (Col.csd_hasRatBasis _ (Col.MtKCSD_rat W Ch sel τ.1 hX (j.1 + 1) _))
  hpos := fun v => (Col.mtK_rat W Ch sel τ.1 hX (j.1 + 1)).posH _ v
  act := Col.unipotentActionClassSum_good W Ch sel τ.1 hX (j.1 + 1) _
  actRat := Col.unipotentActionClassSum_rational W Ch sel τ.1 hX (j.1 + 1) _
  comm := heckeCSD_comm _ _ _ _ _ (commL j τ)
  split := heckeCSD_split _ _ _ _ _ (splitL j τ)
  opG := fun i g => heckeCSD_comm_trRep _ _ _ _ _ _ _ i g
  blocks := Col.blockOk_firstValA (fun (P : ↥(offSub ∅ Pr.vGs (Col.rowSG Pr sel τ.1) S0)) =>
      Ch.muVal j P.1.1 * xiVal τ.1 P.1.1) (fun P => Ch.etaVal P.1.1) (q := fun P => Col.SplitOff.q P.1) R.r
    R.t_odd.pos (fun P => Col.SplitOff.q_ne_zero P.1)
  q_pos := fun P => Nat.pos_of_ne_zero (Col.SplitOff.q_ne_zero P.1)
  pl_inj := Subtype.val_injective
end Inst
end Formalism.L2.DIV
end
end
section
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
section Inst
variable {X : Col.Fields} {Pr : Col.Primes X} {R : Ranks} (W : Col.Wts X Pr.Word R) (Ch : Col.Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
variable (hX : X.Ok) (v0 : InfinitePlace X.K) (TU : Finset (Tup X.F X.E X.K S))
  (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
  (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
theorem colFam_ok (hH : ColHyp W Ch sel v0 TU Xg S0) : (colFam W Ch sel hX v0 TU Xg S0 xiVal).Ok 1 where
  conj := hH.conj
  tup_fin := tupF_finite TU
  irr := hH.irr
  what₂ := colFam_rows_ok W Ch sel hX v0 TU Xg S0 xiVal hH.commR hH.splitR
  lifts := colFam_lifts_ok W Ch sel hX v0 TU Xg S0 xiVal hH.commL hH.splitL
end Inst
end Formalism.L2.DIV
end
end
section
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
section Inst
variable {X : Col.Fields} {Pr : Col.Primes X} {R : Ranks} (W : Col.Wts X Pr.Word R) (Ch : Col.Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (hX : X.Ok)
variable (v0 : InfinitePlace X.K) (TU : Finset (Tup X.F X.E X.K S))
  (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
  (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
  (trIv : Fin R.m → (Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K) → Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K)
theorem colFam3_ok (hH : ColHyp3 W Ch sel v0 TU Xg S0) : (colFam3 W Ch sel hX v0 TU Xg S0 xiVal trIv).Ok3 1 where
  ok2 := colFam_ok W Ch sel hX v0 TU Xg S0 xiVal hH.base
  what₂ τ :=
    { comm := heckeCSDAll_comm _ _ _ _ _ (hH.commAllR τ)
      split := heckeCSDI_split _ _ _ _ _ (hH.splitIR τ)
      opG := fun k g => heckeCSDI_comm_trRep _ _ _ _ _ _ _ k g
      plI_inj := Subtype.val_injective }
  lifts j τ :=
    { comm := heckeCSDAll_comm _ _ _ _ _ (hH.commAllL j τ)
      split := heckeCSDI_split _ _ _ _ _ (hH.splitIL j τ)
      opG := fun k g => heckeCSDI_comm_trRep _ _ _ _ _ _ _ k g
      plI_inj := Subtype.val_injective }
end Inst
end Formalism.L2.DIV
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {X : Col.Fields} {Pr : Col.Primes X} {R : Ranks} (W : Col.Wts X Pr.Word R) (Ch : Col.Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (hX : X.Ok)
variable (v0 : InfinitePlace X.K) {TU TC : Finset (Tup X.F X.E X.K S)} (h : TU ⊆ TC)
  (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
  (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
  (trIv : Fin R.m → (Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K) → Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K)
include h
theorem solution (hH : ColHyp3 W Ch sel v0 TC Xg S0) : (colFam3 W Ch sel hX v0 TU Xg S0 xiVal trIv).Ok3 1 := by
  exact column_family_ok_restrict_subtype (h := h) (hO := colFam3_ok (hH := hH) ..) ..
