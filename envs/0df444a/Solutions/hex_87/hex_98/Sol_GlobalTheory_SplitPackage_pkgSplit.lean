-- Prove2me | solution 1 for GlobalTheory.SplitPackage.pkgSplit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:26:36.130157+00:00
-- url     : https://prove2.me/submissions/078d26a1-f33a-4320-a342-887c2f99c9e9

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_e8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsCanonGaugeMapFB
import Definitions.hex_48.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CmHostIdempotentTraceEqOne
import Definitions.hex_82.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SupplyExtend
import Definitions.hex_d0.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmTypeFrobeniusOrbitsLabelAtSplitPrimeStatement
import Definitions.hex_79.hex_94.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RowDataSuppliedAtPairsOfPlacesStatement
import Definitions.hex_d4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEmbeddingsIntegralAndDistinctModMaximal
import Definitions.hex_ea.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsClosedCompleteFieldOverPlace
import Definitions.hex_3e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIdempotentFrobeniusOrbitUnramified
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RestDegAdd
import Definitions.hex_d0.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitPrimeDepthDataExistsAtPointsProof
import Theorems.hex_a1.hex_5f.Thm_Formalism_HC_HostRaw_two_mem_small
import Theorems.hex_89.hex_44.Thm_GlobalTheory_ChartBaseChange_exists_baseChange
import Theorems.hex_6e.hex_6f.Thm_GlobalTheory_PlaceClosedField_exists_closed_field_over_place
import Theorems.hex_fc.hex_76.Thm_GlobalTheory_QuadTrace_cmHost_idempotent_trace_eq_one
import Theorems.hex_08.hex_20.Thm_GlobalTheory_RowAt_supply_extend
import Theorems.hex_40.hex_c2.Thm_GlobalTheory_RowAt_wtHyp_gap
import Theorems.hex_cc.hex_32.Thm_GlobalTheory_SplitPackage_not_inPsi_conjugate
import Theorems.hex_79.hex_7d.Thm_GlobalTheory_T_cmType_frobenius_orbits_label_at_split_prime
import Theorems.hex_ad.hex_33.Thm_GlobalTheory_T_rowData_supplied_at_pairs_of_places
import Theorems.hex_8f.hex_57.Thm_GlobalTheory_exists_idempotent_of_unramified_place
import Theorems.hex_6b.hex_67.Thm_P2M_GlobalTheory_EmbSep_cmEmbeddings_integral_and_distinct_mod_maximal__5cdb500795d9
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.SplitPackage
theorem solution : (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H) (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], PkgSplitSt Xo c := by
  intro hU E _ _ _ H Dw lv Xo c _ hstar N j pl a hj1 hjm hpl hp hq hdom la h2 hq' hd' hM _ T io e hov y hy C3 nW ν hν
    hsp Tr θ0 C1 hdeg hrows
  obtain ⟨C, _, _, V, ι, hVl, hι, hac, hcpl, hMM, hunit, hnu⟩ :=
    GlobalTheory.PlaceClosedField.exists_closed_field_over_place E H Dw lv Xo c la T io e hov
  obtain ⟨Y, hY⟩ := GlobalTheory.ChartBaseChange.exists_baseChange E H Dw lv Xo c T io y C3 C V ι hι hac hcpl
    (by rw [hVl]; intro h; exact h2 (h ▸ N.H.two_mem_small)) (GlobalTheory.QuadTrace.cmHost_idempotent_trace_eq_one E H hstar) lv.M (hunit _ hM)
  have hunr : ¬ (V.l : ℤ) ∣ NumberField.discr E :=
    hpl.unr V.l V.l_prime (by rw [hVl]; exact h2) (by rw [hVl]; exact hq') (by rw [hVl]; exact hd')
  obtain ⟨d, _, pos, Z, hZ, hne, hbij, hfr⟩ := GlobalTheory.T.cmType_frobenius_orbits_label_at_split_prime E H lv c N pl hpl la T io C V ι hι hVl hMM
    (by rw [hVl]; exact hsp) j
  have hpsi : ∀ z, InPsi H (pl z) := fun z => (hpl.psi _).2 ⟨z, rfl⟩
  have hmk := N.R.m_add_three_le_k
  have hp' : Dw.p = N.R.k + j - 1 := hp
  have hq'' : Dw.q = N.R.m - j := hq
  let lab : Lab E Z d :=
    { tau := fun o => tauSp N pl pos o.1, n := N.R.k - 1, j := j, j' := N.R.m - j, big := fun _ g _ => g = 0 }
  have hsep := (GlobalTheory.EmbSep.cmEmbeddings_integral_and_distinct_mod_maximal' E H lv c T io C V ι hι hunr).2
  have harith : LabArith V io ι lab :=
    { inj := hbij.1
      conj := fun o s => by simp [lab, tauSp]
      frob := fun o g s x => hfr o.1 g s x
      sep := fun x x' hx => hsep _ _ fun h => hx (hbij.1 h)
      unr := fun o g => GlobalTheory.exists_idempotent_of_unramified_place E H lv c T io C V ι hι hunr d _ (hfr o.1 g) }
  have hrank : lab.RankOK Dw := by
    intro o
    refine ⟨fun g s => ?_, fun g s hg => ?_, fun g s hg => ?_⟩
    · change (1 - g = 0) ↔ ¬ g = 0
      revert g; decide
    · change g = 0 at hg
      change Dw.mult (tauSp N pl pos o.1 g s) = N.R.k - 1 + j
      rw [tauSp, if_pos hg]
      have : Dw.mult (pl (pos o.1 s.val)) = Dw.p := if_pos (hpsi _)
      omega
    · change ¬ g = 0 at hg
      change Dw.mult (tauSp N pl pos o.1 g s) = N.R.m - j
      rw [tauSp, if_neg hg]
      have : Dw.mult (ComplexEmbedding.conjugate (pl (pos o.1 s.val))) = Dw.q :=
        if_neg (not_inPsi_conjugate H (hpsi _))
      omega
  have hsup := GlobalTheory.T.rowData_supplied_at_pairs_of_places hU E H Dw lv Xo c hstar T io y C3 C V ι hι lv.M Y hY hy hunr Z d lab harith hbij.2 hrank
    (by change N.R.m - j < N.R.k - 1; omega) (fun o => Or.inr fun _ => rfl) a hdom nW ν (hnu y C3 lv.M a nW ν hν)
  obtain ⟨I, J, fI, fJ, X, F, hn, hbig, hval⟩ := GlobalTheory.RowAt.supply_extend C V d (RPl N.R) Z (N.R.k - 1) (j + (N.R.m - j))
    (fun _ g _ => g = 0) (fun z g s => Dw.mult (tauSp N pl pos z g s))
    (fun z g s => gap (Dw.mult (tauSp N pl pos z g s)) fun i => a (tauSp N pl pos z g s, i)) nW ν hne hsup
  have hwt := GlobalTheory.RowAt.wtHyp_gap E H Dw N j pl a hj1 hjm hpsi hp hq hdom d pos Z (fun _ => 0) (tauSp N pl pos) hZ hbij
    (fun z s => by simp [tauSp])
  refine ⟨d, inferInstance, pos,
    { R := { C := C, V := V, hVl := hVl, I := I, J := J, fI := fI, fJ := fJ, X := X, F := F,
             hn := fun z => ⟨(hn z).1, (hn z).2.trans (by change j + (N.R.m - j) = N.R.m; omega)⟩ }
      Z := Z
      hZ := hZ
      allBig := fun z hz s => ((hbig z hz 0 s).1).2 rfl
      ga := fun z g s => gap (Dw.mult (tauSp N pl pos z g s)) fun i => a (tauSp N pl pos z g s, i)
      W := gapW N pl a
      nW := nW
      T := Tr
      θ0 := θ0
      rest := restOf N Dw pl a
      ν := ν
      wt := ⟨fun z hz g s k hk => ?_, hwt.main, hwt.rest_eq⟩
      what₂ := hrows
      deg := ⟨hdeg.T_one, hdeg.w_pos, hdeg.TW_lo, hdeg.TW_hi, hdeg.th_rng, hdeg.th_m, hdeg.rest_nonneg, hdeg.rest_le⟩
      val := hval }, rfl, rfl⟩
  have h1 := hwt.supp z hz g s k hk
  exact ⟨h1.1, h1.2.trans (hbig z hz g s).2.ge⟩
