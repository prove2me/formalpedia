-- Prove2me | solution 1 for GlobalTheory.InertPackage.pkgInert
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:33:07.795681+00:00
-- url     : https://prove2.me/submissions/dbd86b8b-dc4b-4d46-9494-ffea41f5ac9e

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_e8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsCanonGaugeMapFB
import Definitions.hex_48.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CmHostIdempotentTraceEqOne
import Definitions.hex_82.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SupplyExtend
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlaceLabellingInertFrobeniusNotConj
import Definitions.hex_79.hex_94.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RowDataSuppliedAtPairsOfPlacesStatement
import Definitions.hex_d4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEmbeddingsIntegralAndDistinctModMaximal
import Definitions.hex_ea.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsClosedCompleteFieldOverPlace
import Definitions.hex_3e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIdempotentFrobeniusOrbitUnramified
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RestDegAdd
import Definitions.hex_d1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeDepthDataExistsAtPointsProof
import Theorems.hex_89.hex_44.Thm_GlobalTheory_ChartBaseChange_exists_baseChange
import Theorems.hex_55.hex_2f.Thm_GlobalTheory_GoodDepth_ne_two_of_not_small
import Theorems.hex_0a.hex_a0.Thm_GlobalTheory_InertLabelling_main
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_InertPackage_not_inPsi_conjugate
import Theorems.hex_02.hex_55.Thm_GlobalTheory_InertPackage_zero_eq_bg_iff
import Theorems.hex_6e.hex_6f.Thm_GlobalTheory_PlaceClosedField_exists_closed_field_over_place
import Theorems.hex_fc.hex_76.Thm_GlobalTheory_QuadTrace_cmHost_idempotent_trace_eq_one
import Theorems.hex_08.hex_20.Thm_GlobalTheory_RowAt_supply_extend
import Theorems.hex_40.hex_c2.Thm_GlobalTheory_RowAt_wtHyp_gap
import Theorems.hex_ad.hex_33.Thm_GlobalTheory_T_rowData_supplied_at_pairs_of_places
import Theorems.hex_8f.hex_57.Thm_GlobalTheory_exists_idempotent_of_unramified_place
import Theorems.hex_6b.hex_67.Thm_P2M_GlobalTheory_EmbSep_cmEmbeddings_integral_and_distinct_mod_maximal__5cdb500795d9
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.InertPackage
theorem solution : (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H) (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], PkgInertSt Xo c := by
  intro hUp E _ _ _ H Dw lv Xo c _ hstar N j pl a hj1 hjm hpl hp hq hdom la h2 hqq hdd hM _ T io e hover y hy C3 nW ν hν
    hin hphi TT θ0 C1 hdeg hrows
  obtain ⟨C, _, _, V, ι, hl, hι, hac, hcpl, hla, hunit, hval⟩ := GlobalTheory.PlaceClosedField.exists_closed_field_over_place E H Dw lv Xo c la T io e hover
  have hν' := hval y C3 lv.M a nW ν hν
  have hMu := hunit lv.M hM
  rw [← hl] at h2 hqq hdd hin hphi hdeg hrows ⊢
  obtain ⟨Y, hY⟩ := GlobalTheory.ChartBaseChange.exists_baseChange E H Dw lv Xo c T io y C3 C V ι hι hac hcpl (ne_two_of_not_small h2)
    (GlobalTheory.QuadTrace.cmHost_idempotent_trace_eq_one E H hstar) lv.M hMu
  have hunr : ¬ (V.l : ℤ) ∣ NumberField.discr E := hpl.unr V.l V.l_prime h2 hqq hdd
  obtain ⟨Z, hZ, hZne, heven, hbij, hfr⟩ := GlobalTheory.InertLabelling.main E H lv c N pl hpl la T io C V ι hι hl hla hin hphi j
  have hpsi : ∀ z, InPsi H (pl z) := fun z => (hpl.psi _).2 ⟨z, rfl⟩
  have hmk := N.R.m_add_three_le_k
  let lab : Lab E Z (N.ordP V.l) :=
    { tau := fun o => tauIn N pl V.l o.1
      n := N.R.k - 1
      j := j
      j' := N.R.m - j
      big := fun _ g s => g = RF.bg s }
  have harith : LabArith V io ι lab :=
    { inj := hbij.1
      conj := fun o s => (hfr o.1 0).2 s
      frob := fun o g => (hfr o.1 g).1
      sep := fun x x' hx => (GlobalTheory.EmbSep.cmEmbeddings_integral_and_distinct_mod_maximal' E H lv c T io C V ι hι hunr).2 _ _ fun h => hx (hbij.1 h)
      unr := fun o g => GlobalTheory.exists_idempotent_of_unramified_place E H lv c T io C V ι hι hunr _ _ (hfr o.1 g).1 }
  have hrank : lab.RankOK Dw := by
    intro o
    refine ⟨fun g s => ?_, fun g s hg => ?_, fun g s hg => ?_⟩
    · show 1 - g = RF.bg s ↔ ¬ g = RF.bg s
      generalize RF.bg s = b
      revert g b
      decide
    · have hg' : g = RF.bg s := hg
      show Dw.mult (tauIn N pl V.l o.1 g s) = N.R.k - 1 + j
      unfold tauIn Datum.mult
      rw [if_pos hg']
      refine (if_pos (hpsi _)).trans ?_
      rw [hp]
      show N.R.k + j - 1 = _
      omega
    · have hg' : ¬ g = RF.bg s := hg
      show Dw.mult (tauIn N pl V.l o.1 g s) = N.R.m - j
      unfold tauIn Datum.mult
      rw [if_neg hg']
      exact (if_neg (not_inPsi_conjugate H _ (hpsi _))).trans hq
  have hsup := GlobalTheory.T.rowData_supplied_at_pairs_of_places hUp E H Dw lv Xo c hstar T io y C3 C V ι hι lv.M Y hY hy hunr Z (N.ordP V.l) lab harith
    hbij.2 hrank (show N.R.m - j < N.R.k - 1 by omega) (fun _ => Or.inl ⟨heven, fun s => zero_eq_bg_iff s⟩) a hdom nW ν hν'
  obtain ⟨I, J, fI, fJ, X, F, hn, hbig, hvb⟩ := GlobalTheory.RowAt.supply_extend C V (N.ordP V.l) (RPl N.R) Z (N.R.k - 1) (j + (N.R.m - j))
    (fun _ g s => g = RF.bg s) (fun z g s => Dw.mult (tauIn N pl V.l z g s))
    (fun z g s => gap (Dw.mult (tauIn N pl V.l z g s)) fun i => a (tauIn N pl V.l z g s, i)) nW ν hZne hsup
  have hwt := GlobalTheory.RowAt.wtHyp_gap E H Dw N j pl a hj1 hjm hpsi hp hq hdom (N.ordP V.l) (N.pos V.l) Z RF.bg (tauIn N pl V.l) hZ hbij
    (fun z s => if_pos rfl)
  refine ⟨{ R := { C := C, V := V, hVl := rfl, I := I, J := J, fI := fI, fJ := fJ, X := X, F := F
                   hn := fun z => ⟨(hn z).1, (hn z).2.trans (by show j + (N.R.m - j) = N.R.m; omega)⟩ }
            Z := Z
            hZ := hZ
            alt := fun z hz => ⟨heven, fun s => ((hbig z hz 0 s).1).trans (zero_eq_bg_iff s)⟩
            ga := fun z g s => gap (Dw.mult (tauIn N pl V.l z g s)) fun i => a (tauIn N pl V.l z g s, i)
            W := gapW N pl a
            nW := nW
            T := TT
            θ0 := θ0
            rest := restOf N Dw pl a
            ν := ν
            wt := ⟨fun z hz g s k' hk => ?_, hwt.main, hwt.rest_eq⟩
            what₂ := hrows
            deg := hdeg
            val := hvb }, rfl, rfl⟩
  have h := hwt.supp z hz g s k' hk
  exact ⟨h.1, h.2.trans_eq (hbig z hz g s).2.symm⟩
