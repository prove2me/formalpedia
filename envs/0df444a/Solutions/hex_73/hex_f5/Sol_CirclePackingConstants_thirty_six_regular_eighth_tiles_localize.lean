-- Prove2me | solution 1 for CirclePackingConstants.thirty_six_regular_eighth_tiles_localize
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:58:59.579218+00:00
-- url     : https://prove2.me/submissions/554b3bf0-893a-4b0d-a182-13bbc1dfdccc

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants
import Mathlib.Algebra.Order.Ring.Abs

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace CirclePackingTileRigidity

private structure Span where
  lo : ℤ
  hi : ℤ
  deriving Inhabited, DecidableEq

private abbrev Table := Array Span
private abbrev Coord := Fin 6 → Fin 6 → ℤ
private def cell (t : Table) (a b : Fin 6) := t[b.val*6+a.val]!
private def valid (t : Table) (X : Coord) :=
  ∀ a b, (cell t a b).lo ≤ X a b ∧ X a b ≤ (cell t a b).hi
private def perp (t : Table) (l r b : Fin 6) : ℤ :=
  max ((cell t b l).hi-(cell t b r).lo) ((cell t b r).hi-(cell t b l).lo)
private def adjacent (X Y : Coord) :=
  ∀ l r b : Fin 6, l.val+1=r.val →
    (1536:ℤ)^2 < (|X l b - X r b|+1)^2 + (|Y b l - Y b r|+1)^2

private def stage (t u : Table) : Prop := ∀ a b : Fin 6,
  ((cell u a b).lo ≤ (cell t a b).lo ∨
   ∃ l : Fin 6, l.val+1=a.val ∧ (cell t l b).hi ≤ (cell t a b).lo ∧
     ((cell u a b).lo-(cell t l b).lo)^2 + (perp t l a b + 1)^2 ≤ 1536^2) ∧
  ((cell t a b).hi ≤ (cell u a b).hi ∨
   ∃ r : Fin 6, a.val+1=r.val ∧ (cell t a b).hi ≤ (cell t r b).lo ∧
     ((cell t r b).hi-(cell u a b).hi)^2 + (perp t a r b + 1)^2 ≤ 1536^2)

private instance (t u : Table) : Decidable (stage t u) := by unfold stage; infer_instance

private theorem gap {t : Table} {X Y : Coord} (hx : valid t X) (hy : valid t Y)
    (h : adjacent X Y) {l r b : Fin 6} (hlr : l.val+1=r.val)
    (hord : (cell t l b).hi ≤ (cell t r b).lo)
    {k : ℤ} (hk : k^2 + (perp t l r b+1)^2 ≤ 1536^2) :
    k ≤ X r b-X l b := by
  have hp : |Y b l-Y b r| ≤ perp t l r b := by
    obtain ⟨hll,hlh⟩ := hy b l
    obtain ⟨hrl,hrh⟩ := hy b r
    unfold perp
    apply abs_le.mpr
    constructor <;> omega
  have hh := h l r b hlr
  have horder : X l b ≤ X r b := (hx l b).2.trans (hord.trans (hx r b).1)
  rw [abs_of_nonpos (sub_nonpos.mpr horder)] at hh
  by_contra! hbad
  have hsmall : -(X l b - X r b)+1 ≤ k := by omega
  have hs : (-(X l b-X r b)+1)^2 ≤ k^2 := by
    apply pow_le_pow_left₀ (by omega) hsmall
  have hv : (|Y b l-Y b r|+1)^2 ≤ (perp t l r b+1)^2 := by
    apply pow_le_pow_left₀ (by have := abs_nonneg (Y b l-Y b r); omega) (by omega)
  omega

private theorem advance {t u : Table} {X Y : Coord} (hx : valid t X) (hy : valid t Y)
    (h : adjacent X Y) (hs : stage t u) : valid u X := by
  intro a b
  constructor
  · rcases (hs a b).1 with hu | ⟨l,hl,ho,hk⟩
    · exact hu.trans (hx a b).1
    · have hg := gap hx hy h hl ho hk
      have hh := (hx l b).1
      omega
  · rcases (hs a b).2 with hu | ⟨r,hr,ho,hk⟩
    · exact (hx a b).2.trans hu
    · have hg := gap hx hy h hr ho hk
      have hh := (hx r b).2
      omega

private theorem advanceBoth {t u : Table} {X Y : Coord} (h : adjacent X Y) (v : adjacent Y X)
    (hs : stage t u) (current : valid t X ∧ valid t Y) : valid u X ∧ valid u Y :=
  ⟨advance current.1 current.2 h hs, advance current.2 current.1 v hs⟩

private def t0 : Table := #[
  ⟨0,960⟩, ⟨960,1920⟩, ⟨2880,3840⟩, ⟨3840,4800⟩, ⟨5760,6720⟩, ⟨6720,7680⟩,
  ⟨0,960⟩, ⟨960,1920⟩, ⟨2880,3840⟩, ⟨3840,4800⟩, ⟨5760,6720⟩, ⟨6720,7680⟩,
  ⟨0,960⟩, ⟨960,1920⟩, ⟨2880,3840⟩, ⟨3840,4800⟩, ⟨5760,6720⟩, ⟨6720,7680⟩,
  ⟨0,960⟩, ⟨960,1920⟩, ⟨2880,3840⟩, ⟨3840,4800⟩, ⟨5760,6720⟩, ⟨6720,7680⟩,
  ⟨0,960⟩, ⟨960,1920⟩, ⟨2880,3840⟩, ⟨3840,4800⟩, ⟨5760,6720⟩, ⟨6720,7680⟩,
  ⟨0,960⟩, ⟨960,1920⟩, ⟨2880,3840⟩, ⟨3840,4800⟩, ⟨5760,6720⟩, ⟨6720,7680⟩
]

private def t1 : Table := #[
  ⟨0,722⟩, ⟨1198,1920⟩, ⟨2880,3602⟩, ⟨4078,4800⟩, ⟨5760,6482⟩, ⟨6958,7680⟩,
  ⟨0,722⟩, ⟨1198,1920⟩, ⟨2880,3602⟩, ⟨4078,4800⟩, ⟨5760,6482⟩, ⟨6958,7680⟩,
  ⟨0,722⟩, ⟨1198,1920⟩, ⟨2880,3602⟩, ⟨4078,4800⟩, ⟨5760,6482⟩, ⟨6958,7680⟩,
  ⟨0,722⟩, ⟨1198,1920⟩, ⟨2880,3602⟩, ⟨4078,4800⟩, ⟨5760,6482⟩, ⟨6958,7680⟩,
  ⟨0,722⟩, ⟨1198,1920⟩, ⟨2880,3602⟩, ⟨4078,4800⟩, ⟨5760,6482⟩, ⟨6958,7680⟩,
  ⟨0,722⟩, ⟨1198,1920⟩, ⟨2880,3602⟩, ⟨4078,4800⟩, ⟨5760,6482⟩, ⟨6958,7680⟩
]

private def t2 : Table := #[
  ⟨0,565⟩, ⟨1355,1920⟩, ⟨2880,3445⟩, ⟨4235,4800⟩, ⟨5760,6325⟩, ⟨7115,7680⟩,
  ⟨0,565⟩, ⟨1355,1920⟩, ⟨2880,3445⟩, ⟨4235,4800⟩, ⟨5760,6325⟩, ⟨7115,7680⟩,
  ⟨0,565⟩, ⟨1355,1920⟩, ⟨2880,3445⟩, ⟨4235,4800⟩, ⟨5760,6325⟩, ⟨7115,7680⟩,
  ⟨0,565⟩, ⟨1355,1920⟩, ⟨2880,3445⟩, ⟨4235,4800⟩, ⟨5760,6325⟩, ⟨7115,7680⟩,
  ⟨0,565⟩, ⟨1355,1920⟩, ⟨2880,3445⟩, ⟨4235,4800⟩, ⟨5760,6325⟩, ⟨7115,7680⟩,
  ⟨0,565⟩, ⟨1355,1920⟩, ⟨2880,3445⟩, ⟨4235,4800⟩, ⟨5760,6325⟩, ⟨7115,7680⟩
]

private def t3 : Table := #[
  ⟨0,493⟩, ⟨1427,1920⟩, ⟨2880,3373⟩, ⟨4307,4800⟩, ⟨5760,6253⟩, ⟨7187,7680⟩,
  ⟨0,493⟩, ⟨1427,1920⟩, ⟨2880,3373⟩, ⟨4307,4800⟩, ⟨5760,6253⟩, ⟨7187,7680⟩,
  ⟨0,493⟩, ⟨1427,1920⟩, ⟨2880,3373⟩, ⟨4307,4800⟩, ⟨5760,6253⟩, ⟨7187,7680⟩,
  ⟨0,493⟩, ⟨1427,1920⟩, ⟨2880,3373⟩, ⟨4307,4800⟩, ⟨5760,6253⟩, ⟨7187,7680⟩,
  ⟨0,493⟩, ⟨1427,1920⟩, ⟨2880,3373⟩, ⟨4307,4800⟩, ⟨5760,6253⟩, ⟨7187,7680⟩,
  ⟨0,493⟩, ⟨1427,1920⟩, ⟨2880,3373⟩, ⟨4307,4800⟩, ⟨5760,6253⟩, ⟨7187,7680⟩
]

private def t4 : Table := #[
  ⟨0,466⟩, ⟨1454,1919⟩, ⟨2881,3346⟩, ⟨4334,4799⟩, ⟨5761,6226⟩, ⟨7214,7680⟩,
  ⟨0,466⟩, ⟨1454,1919⟩, ⟨2881,3346⟩, ⟨4334,4799⟩, ⟨5761,6226⟩, ⟨7214,7680⟩,
  ⟨0,466⟩, ⟨1454,1919⟩, ⟨2881,3346⟩, ⟨4334,4799⟩, ⟨5761,6226⟩, ⟨7214,7680⟩,
  ⟨0,466⟩, ⟨1454,1919⟩, ⟨2881,3346⟩, ⟨4334,4799⟩, ⟨5761,6226⟩, ⟨7214,7680⟩,
  ⟨0,466⟩, ⟨1454,1919⟩, ⟨2881,3346⟩, ⟨4334,4799⟩, ⟨5761,6226⟩, ⟨7214,7680⟩,
  ⟨0,466⟩, ⟨1454,1919⟩, ⟨2881,3346⟩, ⟨4334,4799⟩, ⟨5761,6226⟩, ⟨7214,7680⟩
]

private def t5 : Table := #[
  ⟨0,456⟩, ⟨1463,1883⟩, ⟨2917,3336⟩, ⟨4344,4763⟩, ⟨5797,6217⟩, ⟨7224,7680⟩,
  ⟨0,456⟩, ⟨1463,1883⟩, ⟨2917,3336⟩, ⟨4344,4763⟩, ⟨5797,6217⟩, ⟨7224,7680⟩,
  ⟨0,456⟩, ⟨1463,1883⟩, ⟨2917,3336⟩, ⟨4344,4763⟩, ⟨5797,6217⟩, ⟨7224,7680⟩,
  ⟨0,456⟩, ⟨1463,1883⟩, ⟨2917,3336⟩, ⟨4344,4763⟩, ⟨5797,6217⟩, ⟨7224,7680⟩,
  ⟨0,456⟩, ⟨1463,1883⟩, ⟨2917,3336⟩, ⟨4344,4763⟩, ⟨5797,6217⟩, ⟨7224,7680⟩,
  ⟨0,456⟩, ⟨1463,1883⟩, ⟨2917,3336⟩, ⟨4344,4763⟩, ⟨5797,6217⟩, ⟨7224,7680⟩
]

private def t6 : Table := #[
  ⟨0,417⟩, ⟨1466,1870⟩, ⟨2929,3297⟩, ⟨4383,4751⟩, ⟨5810,6214⟩, ⟨7263,7680⟩,
  ⟨0,406⟩, ⟨1477,1859⟩, ⟨2940,3286⟩, ⟨4394,4740⟩, ⟨5821,6203⟩, ⟨7274,7680⟩,
  ⟨0,406⟩, ⟨1477,1859⟩, ⟨2940,3286⟩, ⟨4394,4740⟩, ⟨5821,6203⟩, ⟨7274,7680⟩,
  ⟨0,406⟩, ⟨1477,1859⟩, ⟨2940,3286⟩, ⟨4394,4740⟩, ⟨5821,6203⟩, ⟨7274,7680⟩,
  ⟨0,406⟩, ⟨1477,1859⟩, ⟨2940,3286⟩, ⟨4394,4740⟩, ⟨5821,6203⟩, ⟨7274,7680⟩,
  ⟨0,417⟩, ⟨1466,1870⟩, ⟨2929,3297⟩, ⟨4383,4751⟩, ⟨5810,6214⟩, ⟨7263,7680⟩
]

private def t7 : Table := #[
  ⟨0,392⟩, ⟨1478,1816⟩, ⟨2947,3270⟩, ⟨4410,4733⟩, ⟨5864,6202⟩, ⟨7288,7680⟩,
  ⟨0,375⟩, ⟨1484,1799⟩, ⟨2964,3253⟩, ⟨4427,4716⟩, ⟨5881,6196⟩, ⟨7305,7680⟩,
  ⟨0,366⟩, ⟨1493,1790⟩, ⟨2973,3244⟩, ⟨4436,4707⟩, ⟨5890,6187⟩, ⟨7314,7680⟩,
  ⟨0,366⟩, ⟨1493,1790⟩, ⟨2973,3244⟩, ⟨4436,4707⟩, ⟨5890,6187⟩, ⟨7314,7680⟩,
  ⟨0,375⟩, ⟨1484,1799⟩, ⟨2964,3253⟩, ⟨4427,4716⟩, ⟨5881,6196⟩, ⟨7305,7680⟩,
  ⟨0,392⟩, ⟨1478,1816⟩, ⟨2947,3270⟩, ⟨4410,4733⟩, ⟨5864,6202⟩, ⟨7288,7680⟩
]

private def t8 : Table := #[
  ⟨0,332⟩, ⟨1484,1781⟩, ⟨2967,3242⟩, ⟨4438,4713⟩, ⟨5899,6196⟩, ⟨7348,7680⟩,
  ⟨0,300⟩, ⟨1499,1748⟩, ⟨2989,3210⟩, ⟨4470,4691⟩, ⟨5932,6181⟩, ⟨7380,7680⟩,
  ⟨0,285⟩, ⟨1505,1734⟩, ⟨3003,3196⟩, ⟨4484,4677⟩, ⟨5946,6175⟩, ⟨7395,7680⟩,
  ⟨0,285⟩, ⟨1505,1734⟩, ⟨3003,3196⟩, ⟨4484,4677⟩, ⟨5946,6175⟩, ⟨7395,7680⟩,
  ⟨0,300⟩, ⟨1499,1748⟩, ⟨2989,3210⟩, ⟨4470,4691⟩, ⟨5932,6181⟩, ⟨7380,7680⟩,
  ⟨0,332⟩, ⟨1484,1781⟩, ⟨2967,3242⟩, ⟨4438,4713⟩, ⟨5899,6196⟩, ⟨7348,7680⟩
]

private def t9 : Table := #[
  ⟨0,282⟩, ⟨1499,1736⟩, ⟨2990,3204⟩, ⟨4476,4690⟩, ⟨5944,6181⟩, ⟨7398,7680⟩,
  ⟨0,239⟩, ⟨1509,1694⟩, ⟨3015,3173⟩, ⟨4507,4665⟩, ⟨5986,6171⟩, ⟨7441,7680⟩,
  ⟨0,220⟩, ⟨1514,1675⟩, ⟨3026,3154⟩, ⟨4526,4654⟩, ⟨6005,6166⟩, ⟨7460,7680⟩,
  ⟨0,220⟩, ⟨1514,1675⟩, ⟨3026,3154⟩, ⟨4526,4654⟩, ⟨6005,6166⟩, ⟨7460,7680⟩,
  ⟨0,239⟩, ⟨1509,1694⟩, ⟨3015,3173⟩, ⟨4507,4665⟩, ⟨5986,6171⟩, ⟨7441,7680⟩,
  ⟨0,282⟩, ⟨1499,1736⟩, ⟨2990,3204⟩, ⟨4476,4690⟩, ⟨5944,6181⟩, ⟨7398,7680⟩
]

private def t10 : Table := #[
  ⟨0,227⟩, ⟨1509,1687⟩, ⟨3016,3170⟩, ⟨4510,4664⟩, ⟨5993,6171⟩, ⟨7453,7680⟩,
  ⟨0,176⟩, ⟨1518,1648⟩, ⟨3034,3138⟩, ⟨4542,4646⟩, ⟨6032,6162⟩, ⟨7504,7680⟩,
  ⟨0,151⟩, ⟨1524,1626⟩, ⟨3042,3124⟩, ⟨4556,4638⟩, ⟨6054,6156⟩, ⟨7529,7680⟩,
  ⟨0,151⟩, ⟨1524,1626⟩, ⟨3042,3124⟩, ⟨4556,4638⟩, ⟨6054,6156⟩, ⟨7529,7680⟩,
  ⟨0,176⟩, ⟨1518,1648⟩, ⟨3034,3138⟩, ⟨4542,4646⟩, ⟨6032,6162⟩, ⟨7504,7680⟩,
  ⟨0,227⟩, ⟨1509,1687⟩, ⟨3016,3170⟩, ⟨4510,4664⟩, ⟨5993,6171⟩, ⟨7453,7680⟩
]

private def t11 : Table := #[
  ⟨0,169⟩, ⟨1518,1645⟩, ⟨3034,3136⟩, ⟨4544,4646⟩, ⟨6035,6162⟩, ⟨7511,7680⟩,
  ⟨0,122⟩, ⟨1526,1608⟩, ⟨3048,3114⟩, ⟨4566,4632⟩, ⟨6072,6154⟩, ⟨7558,7680⟩,
  ⟨0,97⟩, ⟨1529,1592⟩, ⟨3056,3105⟩, ⟨4575,4624⟩, ⟨6088,6151⟩, ⟨7583,7680⟩,
  ⟨0,97⟩, ⟨1529,1592⟩, ⟨3056,3105⟩, ⟨4575,4624⟩, ⟨6088,6151⟩, ⟨7583,7680⟩,
  ⟨0,122⟩, ⟨1526,1608⟩, ⟨3048,3114⟩, ⟨4566,4632⟩, ⟨6072,6154⟩, ⟨7558,7680⟩,
  ⟨0,169⟩, ⟨1518,1645⟩, ⟨3034,3136⟩, ⟨4544,4646⟩, ⟨6035,6162⟩, ⟨7511,7680⟩
]

private def t12 : Table := #[
  ⟨0,119⟩, ⟨1526,1605⟩, ⟨3049,3114⟩, ⟨4566,4631⟩, ⟨6075,6154⟩, ⟨7561,7680⟩,
  ⟨0,77⟩, ⟨1531,1581⟩, ⟨3059,3098⟩, ⟨4582,4621⟩, ⟨6099,6149⟩, ⟨7603,7680⟩,
  ⟨0,59⟩, ⟨1533,1571⟩, ⟨3063,3089⟩, ⟨4591,4617⟩, ⟨6109,6147⟩, ⟨7621,7680⟩,
  ⟨0,59⟩, ⟨1533,1571⟩, ⟨3063,3089⟩, ⟨4591,4617⟩, ⟨6109,6147⟩, ⟨7621,7680⟩,
  ⟨0,77⟩, ⟨1531,1581⟩, ⟨3059,3098⟩, ⟨4582,4621⟩, ⟨6099,6149⟩, ⟨7603,7680⟩,
  ⟨0,119⟩, ⟨1526,1605⟩, ⟨3049,3114⟩, ⟨4566,4631⟩, ⟨6075,6154⟩, ⟨7561,7680⟩
]

private def tile (a : Fin 6) : ℤ := ((3*a.val/2 : ℕ) : ℤ)

/-- Localization to the six occupied eighth-grid tiles along each axis forces
all mesh labels within 128 of their regular Cartesian grid vertices. -/
theorem regular_tiles_force_grid_neighborhood (X Y : Fin 6 → Fin 6 → ℤ)
    (hx : ∀ a b, 960 * tile a ≤ X a b ∧ X a b ≤ 960 * (tile a+1))
    (hy : ∀ a b, 960 * tile a ≤ Y a b ∧ Y a b ≤ 960 * (tile a+1))
    (h : ∀ l r b : Fin 6, l.val+1=r.val →
      (1536:ℤ)^2 < (|X l b-X r b|+1)^2 + (|Y b l-Y b r|+1)^2)
    (v : ∀ l r b : Fin 6, l.val+1=r.val →
      (1536:ℤ)^2 < (|Y l b-Y r b|+1)^2 + (|X b l-X b r|+1)^2) :
    ∀ a b : Fin 6, |X a b-1536*a.val| < 128 ∧ |Y a b-1536*a.val| < 128 := by
  have seed : ∀ a b : Fin 6, (cell t0 a b).lo = 960*tile a ∧ (cell t0 a b).hi = 960*(tile a+1) := by decide
  have s0 : valid t0 X ∧ valid t0 Y := by
    constructor
    · intro a b
      simpa only [(seed a b).1,(seed a b).2] using hx a b
    · intro a b
      simpa only [(seed a b).1,(seed a b).2] using hy a b
  have s1 := advanceBoth h v (by decide : stage t0 t1) s0
  have s2 := advanceBoth h v (by decide : stage t1 t2) s1
  have s3 := advanceBoth h v (by decide : stage t2 t3) s2
  have s4 := advanceBoth h v (by decide : stage t3 t4) s3
  have s5 := advanceBoth h v (by decide : stage t4 t5) s4
  have s6 := advanceBoth h v (by decide : stage t5 t6) s5
  have s7 := advanceBoth h v (by decide : stage t6 t7) s6
  have s8 := advanceBoth h v (by decide : stage t7 t8) s7
  have s9 := advanceBoth h v (by decide : stage t8 t9) s8
  have s10 := advanceBoth h v (by decide : stage t9 t10) s9
  have s11 := advanceBoth h v (by decide : stage t10 t11) s10
  have s12 := advanceBoth h v (by decide : stage t11 t12) s11
  have fine : ∀ a b : Fin 6, 1536*(a.val:ℤ)-128 < (cell t12 a b).lo ∧
      (cell t12 a b).hi < 1536*(a.val:ℤ)+128 := by decide
  intro a b
  obtain ⟨hxl,hxh⟩ := s12.1 a b
  obtain ⟨hyl,hyh⟩ := s12.2 a b
  obtain ⟨hl,hh⟩ := fine a b
  constructor <;> apply abs_lt.mpr <;> omega

end CirclePackingTileRigidity

theorem solution
    (q : Fin 6 → Fin 6 → ℤ × ℤ)
    (hbox : ∀ a b : Fin 6,
      960 * ((3 * a.val / 2 : ℕ) : ℤ) ≤ (q a b).1 ∧
      (q a b).1 ≤ 960 * (((3 * a.val / 2 : ℕ) : ℤ) + 1) ∧
      960 * ((3 * b.val / 2 : ℕ) : ℤ) ≤ (q a b).2 ∧
      (q a b).2 ≤ 960 * (((3 * b.val / 2 : ℕ) : ℤ) + 1))
    (hsep : ∀ a b c d : Fin 6, a ≠ c ∨ b ≠ d →
      (1536 : ℤ)^2 < (|(q a b).1 - (q c d).1|+1)^2 +
        (|(q a b).2 - (q c d).2|+1)^2) :
    ∀ a b : Fin 6, |(q a b).1 - 1536 * a.val| < 128 ∧
      |(q a b).2 - 1536 * b.val| < 128 := by
  let X (a b : Fin 6) := (q a b).1
  let Y (a b : Fin 6) := (q b a).2
  have horizontal (l r b : Fin 6) (hlr : l.val+1=r.val) :
      (1536:ℤ)^2 < (|X l b-X r b|+1)^2 + (|Y b l-Y b r|+1)^2 := by
    have hne : l ≠ r := by intro he; subst r; omega
    exact hsep l b r b (Or.inl hne)
  have vertical (l r b : Fin 6) (hlr : l.val+1=r.val) :
      (1536:ℤ)^2 < (|Y l b-Y r b|+1)^2 + (|X b l-X b r|+1)^2 := by
    have hne : l ≠ r := by intro he; subst r; omega
    rw [add_comm]
    exact hsep b l b r (Or.inr hne)
  have hh := CirclePackingTileRigidity.regular_tiles_force_grid_neighborhood X Y
    (fun a b => ⟨(hbox a b).1, (hbox a b).2.1⟩)
    (fun a b => (hbox b a).2.2) horizontal vertical
  exact fun a b => ⟨(hh a b).1, (hh b a).2⟩

