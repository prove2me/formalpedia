-- Prove2me | solution 1 for GlobalTheory.GeoLevel.mu_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T00:02:50.802479+00:00
-- url     : https://prove2.me/submissions/5567bcfb-e080-44ee-a1b1-e93977366789

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFramedPointOfLevelMove
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_23.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevActMemMlat
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Definitions.hex_35.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActLevMemCuspA
import Theorems.hex_15.hex_42.Thm_GlobalTheory_GeoLevel_castDict_mu
import Theorems.hex_fd.hex_36.Thm_GlobalTheory_GeoLevel_mem_places_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d2.hex_ec.Thm_Formalism_IndefR_FWT_chiTie_of_chiR
import Theorems.hex_e5.hex_eb.Thm_Formalism_IndefR_FWT_res_embLL
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_GeoLevel_exists_half_elements
import Theorems.hex_b1.hex_ae.Thm_GlobalTheory_GeoLevel_exists_root_char
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.L2.Pj Formalism.IndefR.FWT
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
namespace GlobalTheory.GeoLevel
theorem _root_.solution (hR : R.toLevCh.Is A.μ0) (ht : TieIn T R κ v₀) (hpb : T.pb = R.C.P.pb) (i : Fin D.R.m) {σ : T.Q.c.F →+* ℂ}
    (hσ : GoodEmb T.Q.c σ) (hV : T.V ((i : ℕ) + 1) σ = Wc D i) {g : G} {k : GA D (Wc D i)}
    (hk : Lev.IsLevelLift (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g) k) :
    ∃ y : T.Q.c.F, D.what₂.embLL (algebraMap T.Q.c.F D.what₂.LL y) = (chiC R i g : ℂ) ∧
      σ y * castDict hV (T.mu ((i : ℕ) + 1) σ) k = 1 := by
  obtain ⟨a, b, s, s', hb, hs, hs', hin, hout⟩ := exists_half_elements T.Q.l R.Pg (mem_places_iff hR ht.laws.toLawsM hpb)
  have hM : T.Q.l.M = D.host.g 0 * D.host.g 1 := ht.laws.pins.2.1.1
  obtain ⟨x, hx, hroot, hval⟩ := exists_root_char (L := R.datWp i R.triv) (rank_Wc i).symm hk (hR.mu0 i) (R.C.isMu0 i).tame
    T.Q.l.M (fun P hP => (R.C.isMu0 i).unr P fun n hn => hP (by
      have hn' : ((D.host.g n : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal := hn
      rw [hM, Nat.cast_mul]
      fin_cases n
      · exact Ideal.mul_mem_right _ _ hn'
      · exact Ideal.mul_mem_left _ _ hn'))
    (fun P => (R.chi ((i : ℕ) + 1) P)⁻¹) (hR.chi i) a b s s' hb hs hs' hin hout
  obtain ⟨y, hy0, hy⟩ := ht.laws.muConj _ (inR i) σ hσ x hx
  have h1 : ((R.mu0 ((i : ℕ) + 1) x : Circle) : ℂ) = (chiC R i g : ℂ)⁻¹ := by
    rw [hval, chiC, Units.coe_prod, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun P _ => Units.val_inv_eq_inv_val _
  rw [chiTie_of_chiR T R ht.alg ht.laws.pins.2.2.1 ht.chiR i, h1] at hy0
  have h2 : ∀ z, D.what₂.embLL (algebraMap T.Q.c.F D.what₂.LL z) = T.σ₀ z :=
    RingHom.congr_fun (res_embLL T ht.alg ht.laws.pins.2.2.1)
  refine ⟨y⁻¹, by rw [h2, map_inv₀, ← hy0, inv_inv], ?_⟩
  rw [castDict_mu (ht.laws.muVal _ (inR i) σ hσ) hV hroot, map_inv₀, ← hy]
  exact inv_mul_cancel₀ (Circle.coe_ne_zero _)
end GlobalTheory.GeoLevel
