-- Prove2me | solution 1 for GlobalTheory.Relabel.TwIso.tauHom_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:12:09.571291+00:00
-- url     : https://prove2.me/submissions/815c34e2-beda-4606-b82c-b473abdb0b6d

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_c3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistIsoTorsionRepresentativeMulEquiv
import Theorems.hex_d3.hex_cf.Thm_P2M_GlobalTheory_Relabel_TwIso_twistMap_bijective__3b69f74fe830
import Theorems.hex_cf.hex_ba.Thm_GlobalTheory_Relabel_TwIso_isoG_bijective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
noncomputable section
open GlobalTheory GlobalTheory.Relabel GlobalTheory.Relabel.TwIso
variable {O : Type} [CommRing O] {N N' : NumD O} {k : ℕ} (β : N.Form k) (u : Oˣ)
variable {β u} (J : NumD.Iso (N.twist β u) N')
namespace GlobalTheory.Relabel.TwIso
theorem _root_.solution {r : Oˣ} {j : ℕ} (h : r ^ j = u) : Function.Bijective (tauHom J h) := by
  constructor
  · intro q₁ q₂ hq
    have h1 : J.e q₁.1.1.toAdd = J.e q₂.1.1.toAdd := congrArg (fun q => q.1.1.toAdd) hq
    have h2 : isoG J (twP β u r q₁.1.1.toAdd q₁.1.2) = isoG J (twP β u r q₂.1.1.toAdd q₂.1.2) :=
      congrArg (fun q => q.1.2) hq
    have e1 : q₁.1.1.toAdd = q₂.1.1.toAdd := J.e.injective h1
    rw [e1] at h2
    have e2 := (twistMap_bijective₂ β u r _).1 ((isoG_bijective J).1 h2)
    exact Subtype.ext (Prod.ext (Multiplicative.toAdd.injective e1) e2)
  · intro q'
    obtain ⟨g', hg'⟩ := (isoG_bijective J).2 q'.1.2
    obtain ⟨g, hg⟩ := (twistMap_bijective₂ β u r (J.e.symm q'.1.1.toAdd)).2 g'
    refine ⟨⟨(Multiplicative.ofAdd (J.e.symm q'.1.1.toAdd), g), ?_⟩, ?_⟩
    · have hq := N'.mem_QT.1 q'.2
      have e0 : twP β u r (J.e.symm q'.1.1.toAdd) g ^ j = twP β u u (J.e.symm q'.1.1.toAdd) (g ^ j) :=
        (twistMap_pow β u r (J.e.symm q'.1.1.toAdd) g j).trans
          (congrArg (fun s => twP β u s (J.e.symm q'.1.1.toAdd) (g ^ j)) h)
      have hq2 : isoG J (twP β u u (J.e.symm q'.1.1.toAdd) (g ^ j)) = N'.io q'.1.1.toAdd :=
        (congrArg (isoG J) e0.symm).trans ((map_pow (isoG J) _ j).trans
          ((congrArg (fun t => isoG J t ^ j) hg).trans ((congrArg (· ^ j) hg').trans hq)))
      have hio : isoG J (twP β u u (J.e.symm q'.1.1.toAdd) (N.io (J.e.symm q'.1.1.toAdd))) = N'.io q'.1.1.toAdd :=
        (congrArg (isoG J) (twistMap_io β u (J.e.symm q'.1.1.toAdd))).trans
          ((isoG_io J _).trans (congrArg N'.io (J.e.apply_symm_apply _)))
      exact N.mem_QT.2 ((twistMap_bijective₂ β u u _).1 ((isoG_bijective J).1 (hq2.trans hio.symm)))
    · refine Subtype.ext (Prod.ext ?_ ?_)
      · show Multiplicative.ofAdd (J.e (J.e.symm q'.1.1.toAdd)) = q'.1.1
        rw [J.e.apply_symm_apply]
        rfl
      · exact (congrArg (isoG J) hg).trans hg'
end GlobalTheory.Relabel.TwIso
