-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.shape_zero_trivialDatum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:57:54.757768+00:00
-- url     : https://prove2.me/submissions/3ba93113-1784-4452-999d-77ac587244d7

import Definitions.hex_2e.hex_8e.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraRec
import Definitions.hex_90.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwistRecordRowDimensionZero
import Definitions.hex_26.hex_11.Def_Formalism_SharpRestriction_InertJacobiLevels_TrivialDatumMultiplicitySpaceSubsingleton
import Theorems.hex_ce.hex_6a.Thm_Formalism_MainNotions_Inhab_trivialDatum_multiplicity_subsingleton
import Theorems.hex_d1.hex_8c.Thm_Formalism_MainNotions_Inhab_trivialDatum_ambient_subsingleton
import Theorems.hex_db.hex_dc.Thm_Formalism_MainNotions_Inhab_trivialDatum_metricLattice_subsingleton
import Theorems.hex_9d.hex_5b.Thm_Formalism_MainNotions_Inhab_trivialDatum_multiplicity_space_subsingleton
import Theorems.hex_41.hex_88.Thm_Formalism_MainNotions_Inhab_trivialDatum_error_space_subsingleton
import Theorems.hex_90.hex_46.Thm_Formalism_MainNotions_Inhab_trivialDatum_radical_subsingleton
import Theorems.hex_40.hex_cf.Thm_Formalism_MainNotions_Inhab_trivialDatum_nu_subsingleton
import Theorems.hex_47.hex_c4.Thm_Formalism_MainNotions_Inhab_trivialDatum_lattice_subsingleton
import Theorems.hex_88.hex_3a.Thm_Formalism_MainNotions_Inhab_trivialDatum_twisted_points_isEmpty
import Theorems.hex_bb.hex_6a.Thm_Formalism_MainNotions_Inhab_trivialDatum_metricVector_subsingleton
import Theorems.hex_78.hex_23.Thm_Formalism_MainNotions_Inhab_trivialDatum_forms_subsingleton
import Theorems.hex_e5.hex_16.Thm_Formalism_MainNotions_Inhab_trivialDatum_mem_base_lattice
import Theorems.hex_80.hex_af.Thm_Formalism_MainNotions_Inhab_trivialDatum_gammaDiscriminant_eq
import Theorems.hex_bf.hex_d7.Thm_Formalism_MainNotions_Inhab_trivialDatum_class_zero_equiv
import Theorems.hex_41.hex_76.Thm_Formalism_MainNotions_Inhab_trivialDatum_twisted_classes_isEmpty
import Theorems.hex_19.hex_2b.Thm_Formalism_MainNotions_Inhab_trivialDatum_isEmpty_local
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions NumberField IsDedekindDomain
variable {R : Ranks} (H : Host R)
variable (hc : Tau2 R → HCParam R) (Del : ℚ) (hDel : 0 < Del)
  (hgap : ∀ (τ : Tau2 R) (l : ℕ) (h : l + 1 < R.k - 1),
    (hc τ).v ⟨l, by omega⟩ - (hc τ).v ⟨l + 1, h⟩ = 4 * Del)
  (hlet : ∀ (τ : Tau2 R) (l : ℕ) (h : l < R.k - 2),
    (hc τ).u ⟨l + 1, by omega⟩ = (hc τ).v ⟨l, by omega⟩ - 1 / 2)
  (cdS : ∀ (n : ℕ) (_ : Fin n → Bool), NNReal) (hcdS : ∀ n ε, 0 < cdS n ε)
  (dsg : Tau2 R → ℝ) (hdsg : ∀ ρ, 0 < dsg ρ) (etaF : ℝ)
variable (hv : ℝ) (vol : @HSpace H.E _ _ H.cmStar → ℝ) (hvol : ∀ W, 0 < vol W) (K : ClsPkg)
  (T : ℕ) [hT : Fact T.Prime] (Dst : ℝ) (hD : 0 < Dst) (du : ℕ) (hdu : 0 < du) (Gam : ℝ) (hG : 1 < Gam)
  (hwin : (mem3 hc K T Dst hD du hdu Gam hG).A.Tstar ≤ (T : ℝ) ∧
    (T : ℝ) ≤ (1 + 1 / ((R.f : ℝ) * R.k)) * (mem3 hc K T Dst hD du hdu Gam hG).A.Tstar)
  (hg : ∀ k, (placesOver H.E (H.g k)).ncard = Module.finrank ℚ H.E) (ht : THyp H)
  (hlev : T ∈ H.levelPrimes) (hpde : T ≠ H.pde ∧ T ≠ H.pde')
  (pz : 𝓞 H.E) (hK : (pz : H.E) ∈ H.K) (hpz : (pz : H.E) * H.conj (pz : H.E) = (T : H.E))
  (hcong : (pz - 1) ∈ Ideal.span {((H.QS * H.q * H.d * (H.g 0 * H.g 1) ^ 2 : ℕ) : 𝓞 H.E)})
  (lat : letI := H.cmStar; ∀ i, K.cls i → Submodule (𝓞 H.E) ((hostSpacesOfNorm H T pz hpz).X i).V)
  (hlat : letI := H.cmStar; ∀ i c, Submodule.IsLattice H.E (lat i c))
  (G : LocalGap H)
  (kb : ∀ j, Tau2 R → Fin (R.sigW j).1 → ℤ) (ks : ∀ j, Tau2 R → Fin (R.sigW j).2 → ℤ)
  (tw : (@placesOf H.E _ _ H.cmStar).Pl → Bool)
  (htw : ∀ w, tw ((@placesOf H.E _ _ H.cmStar).conj w) = tw w)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (hE : ∀ i, IsEmpty (K.cls (i + 1))) (hDG : K.DGam = minkM (2 * R.f * R.N R.m)) : Shape0 (twistRecord H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF hv vol hvol K T Dst hD du hdu Gam hG hwin hg ht hlev hpde pz hK hpz hcong lat hlat G kb ks tw htw) where
  mult := trivialDatum_multiplicity_subsingleton H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF hv vol hvol K T Dst hD du hdu Gam hG hwin hg ht hlev hpde pz hK hpz hcong lat hlat G kb ks tw htw
  amb := trivialDatum_ambient_subsingleton H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF hv vol hvol K T Dst hD du hdu Gam hG hwin hg ht hlev hpde pz hK hpz hcong lat hlat G kb ks tw htw
  mtL := trivialDatum_metricLattice_subsingleton H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF hv vol hvol K T Dst hD du hdu Gam hG hwin hg ht hlev hpde pz hK hpz hcong lat hlat G kb ks tw htw
  mj := trivialDatum_multiplicity_space_subsingleton H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF hv vol hvol K T Dst hD du hdu Gam hG hwin hg ht hlev hpde pz hK hpz hcong lat hlat G kb ks tw htw
  ee0 := trivialDatum_error_space_subsingleton H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF hv vol hvol K T Dst hD du hdu Gam hG hwin hg ht hlev hpde pz hK hpz hcong lat hlat G kb ks tw htw
  rr := trivialDatum_radical_subsingleton H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF hv vol hvol K T Dst hD du hdu Gam hG hwin hg ht hlev hpde pz hK hpz hcong lat hlat G kb ks tw htw
  nu := trivialDatum_nu_subsingleton H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF hv vol hvol K T Dst hD du hdu Gam hG hwin hg ht hlev hpde pz hK hpz hcong lat hlat G kb ks tw htw
  lat := trivialDatum_lattice_subsingleton H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF hv vol hvol K T Dst hD du hdu Gam hG hwin hg ht hlev hpde pz hK hpz hcong lat hlat G kb ks tw htw
  yTw := trivialDatum_twisted_points_isEmpty H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF hv vol hvol K T Dst hD du hdu Gam hG hwin hg ht hlev hpde pz hK hpz hcong lat hlat G kb ks tw htw
  clsTw := trivialDatum_twisted_classes_isEmpty H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF hv vol hvol K T Dst hD du hdu Gam hG hwin hg ht hlev hpde pz hK hpz hcong lat hlat G kb ks tw htw hE
  mtV := trivialDatum_metricVector_subsingleton H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF hv vol hvol K T Dst hD du hdu Gam hG hwin hg ht hlev hpde pz hK hpz hcong lat hlat G kb ks tw htw
  fmN := trivialDatum_forms_subsingleton H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF hv vol hvol K T Dst hD du hdu Gam hG hwin hg ht hlev hpde pz hK hpz hcong lat hlat G kb ks tw htw
  ll0 := trivialDatum_mem_base_lattice H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF hv vol hvol K T Dst hD du hdu Gam hG hwin hg ht hlev hpde pz hK hpz hcong lat hlat G kb ks tw htw
  Ij0 := fun _ _ _ => rfl
  jw0 := fun _ _ _ => rfl
  drows := rfl
  dgam := trivialDatum_gammaDiscriminant_eq H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF hv vol hvol K T Dst hD du hdu Gam hG hwin hg ht hlev hpde pz hK hpz hcong lat hlat G kb ks tw htw
  mink := hDG
  loc := trivialDatum_isEmpty_local H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF hv vol hvol K T Dst hD du hdu Gam hG hwin hg ht hlev hpde pz hK hpz hcong lat hlat G kb ks tw htw
  cls0 := trivialDatum_class_zero_equiv H hc Del hDel hgap hlet cdS hcdS dsg hdsg etaF hv vol hvol K T Dst hD du hdu Gam hG hwin hg ht hlev hpde pz hK hpz hcong lat hlat G kb ks tw htw
end Formalism.MainNotions.Inhab
