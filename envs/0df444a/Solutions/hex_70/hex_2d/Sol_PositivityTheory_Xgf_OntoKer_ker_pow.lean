-- Prove2me | solution 1 for PositivityTheory.Xgf.OntoKer.ker_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:23:11.60687+00:00
-- url     : https://prove2.me/submissions/c5800d54-1eec-43f9-8067-2c78bb2ba297

import Definitions.hex_a1.hex_1e.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoA
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_bb.hex_21.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoKer
import Theorems.hex_bd.hex_f7.Thm_PositivityTheory_Xgf_OntoKer_map_sum_prod
import Theorems.hex_d3.hex_7d.Thm_P2M_PositivityTheory_Xgf_OntoKer___bij_07b785d6d00b
import Theorems.hex_81.hex_66.Thm_PositivityTheory_Xgf_OntoKer_tie_pt
import Theorems.hex_f4.hex_df.Thm_PositivityTheory_Xgf_OntoKer_kap_mem
import Theorems.hex_ce.hex_24.Thm_PositivityTheory_Xgf_OntoKer_qC_npow
import Theorems.hex_13.hex_6f.Thm_PositivityTheory_Xgf_OntoKer_qC_one_of
import Theorems.hex_8f.hex_10.Thm_PositivityTheory_Xgf_OntoKer_qC_onto
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_bb.hex_7e.Thm_PositivityTheory_Xgf_OntoKer_coeff_of_period
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 100000
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.OntoKer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty} {i : Fin FU.n}
  {Z : ∀ b : Bool, Curve0 H (sgnRt H b)} {P : (FU.Di i).La →+ (Fin g → ℂ)} {hP : IsPeriod (FU.Di i) ty P}
  (X : CMPack Z c FU i hP)
namespace PositivityTheory.Xgf.OntoKer
theorem _root_.solution (N : ℕ) (b : Fin g → Bool) (a : ∀ k, PureType.lat hP (sgnRt H (b k))) (hN0 : 0 < N)
    (hN : ∀ y : (FU.Di i).La, N • y ∈ Submodule.span (OK H) (Set.range fun k => (a k : (FU.Di i).La)))
    (x : ∀ k, Over.mk (sC X) ⟶ (X.C (b k)).P.A) (hx : (List.ofFn fun k => x k ≫ X.ψ (b k) (a k)).prod = 1) :
    ∀ k, x k ^ N = 1 := by
  choose sk hsk using fun k => qC_onto X (b k) (x k)
  choose xk hxk using fun k => (Φ_bij X).2 (x k ≫ X.ψ (b k) (a k))
  have e1 : (List.ofFn xk).prod = 1 := by
    apply (Φ_bij X).1
    rw [map_list_prod, List.map_ofFn, map_one, ← hx]
    congr 1
    exact List.ofFn_inj.2 (funext hxk)
  have e2 : FU.ex i P (∑ k, sk k • P (a k)) = 1 := by
    rw [map_sum_prod (FU.ex i P) (FU.ex_add i P hP), ← map_one (Ψ X), ← e1, map_list_prod, List.map_ofFn]
    congr 1
    refine List.ofFn_inj.2 (funext fun k => ?_)
    exact (tie_pt X (b k) (a k) (sk k) (xk k) (by rw [hxk k, hsk k])).symm
  obtain ⟨y, hy⟩ := (FU.ex_ker i P hP _).1 e2
  obtain ⟨α, hα⟩ := coeff_of_period hP b a N hN0 hN sk y hy.symm
  intro k
  rw [hsk k, ← qC_npow, hα k]
  obtain ⟨m, n, hmn⟩ := kap_mem (ty := ty) (b k) (α k)
  exact qC_one_of X (b k) _ (((Z (b k)).lat _).2 ⟨m, n, by rw [hmn]⟩)
end PositivityTheory.Xgf.OntoKer
