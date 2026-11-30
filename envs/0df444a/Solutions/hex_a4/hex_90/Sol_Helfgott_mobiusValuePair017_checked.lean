-- Prove2me | solution 1 for Helfgott.mobiusValuePair017_checked
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-08T22:53:25.233787+00:00
-- url     : https://prove2.me/submissions/605bbcf3-3d4d-4f37-b9ec-f5f2e8efca30

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Mathlib.Tactic


set_option autoImplicit false
namespace Helfgott

lemma mobiusTreeCheck_join (g : ℕ → ℤ) (B d offset : ℕ) (l r : MobiusCertTree)
    (hl : mobiusTreeCheck g B d offset l = true)
    (hr : mobiusTreeCheck g B d (offset + 32 * 2 ^ d) r = true) :
    mobiusTreeCheck g B (d + 1) offset (.branch l r) = true := by
  by_cases hoff : B ≤ offset
  · simp [mobiusTreeCheck, hoff]
  · simpa [mobiusTreeCheck, hoff] using And.intro hl hr

lemma mobiusHarmonicTreeCheck_join (g M : ℕ → ℤ) (Q B d offset upper : ℕ)
    (l r : MobiusHarmonicTree) (hoff : offset < B)
    (hl : mobiusHarmonicTreeCheck g M Q B d offset l = true)
    (hr : mobiusHarmonicTreeCheck g M Q B d (offset + 32 * 2 ^ d) r = true)
    (hu : upper = mobiusHarmonicUpper l + mobiusHarmonicUpper r) :
    mobiusHarmonicTreeCheck g M Q B (d + 1) offset (.branch upper l r) = true := by
  have hoff' : ¬B ≤ offset := not_le.mpr hoff
  simpa [mobiusHarmonicTreeCheck, hoff', Bool.and_assoc, and_assoc] using ⟨hl, hr, hu⟩

end Helfgott
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Helfgott

private abbrev cg : ℕ → ℤ := mobiusTreeValue 16 mobiusTable1200001

private def publishedLeaf : ℕ → MobiusCertTree → ℕ → MobiusCertTree
  | 0, tree, _ => tree
  | d + 1, .branch l r, k =>
      if k < 2 ^ d then publishedLeaf d l k else publishedLeaf d r (k - 2 ^ d)
  | _, tree, _ => tree

private abbrev d8 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 0
private theorem p8 : mobiusTreeCheck cg 1200001 1 278528 d8 = true := by decide +kernel

private abbrev d9 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 1
private theorem p9 : mobiusTreeCheck cg 1200001 1 278592 d9 = true := by decide +kernel

private def d7 : MobiusCertTree := .branch d8 d9
private abbrev d11 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 2
private theorem p11 : mobiusTreeCheck cg 1200001 1 278656 d11 = true := by decide +kernel

private abbrev d12 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 3
private theorem p12 : mobiusTreeCheck cg 1200001 1 278720 d12 = true := by decide +kernel

private def d10 : MobiusCertTree := .branch d11 d12
private def d6 : MobiusCertTree := .branch d7 d10
private abbrev d15 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 4
private theorem p15 : mobiusTreeCheck cg 1200001 1 278784 d15 = true := by decide +kernel

private abbrev d16 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 5
private theorem p16 : mobiusTreeCheck cg 1200001 1 278848 d16 = true := by decide +kernel

private def d14 : MobiusCertTree := .branch d15 d16
private abbrev d18 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 6
private theorem p18 : mobiusTreeCheck cg 1200001 1 278912 d18 = true := by decide +kernel

private abbrev d19 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 7
private theorem p19 : mobiusTreeCheck cg 1200001 1 278976 d19 = true := by decide +kernel

private def d17 : MobiusCertTree := .branch d18 d19
private def d13 : MobiusCertTree := .branch d14 d17
private def d5 : MobiusCertTree := .branch d6 d13
private abbrev d23 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 8
private theorem p23 : mobiusTreeCheck cg 1200001 1 279040 d23 = true := by decide +kernel

private abbrev d24 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 9
private theorem p24 : mobiusTreeCheck cg 1200001 1 279104 d24 = true := by decide +kernel

private def d22 : MobiusCertTree := .branch d23 d24
private abbrev d26 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 10
private theorem p26 : mobiusTreeCheck cg 1200001 1 279168 d26 = true := by decide +kernel

private abbrev d27 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 11
private theorem p27 : mobiusTreeCheck cg 1200001 1 279232 d27 = true := by decide +kernel

private def d25 : MobiusCertTree := .branch d26 d27
private def d21 : MobiusCertTree := .branch d22 d25
private abbrev d30 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 12
private theorem p30 : mobiusTreeCheck cg 1200001 1 279296 d30 = true := by decide +kernel

private abbrev d31 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 13
private theorem p31 : mobiusTreeCheck cg 1200001 1 279360 d31 = true := by decide +kernel

private def d29 : MobiusCertTree := .branch d30 d31
private abbrev d33 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 14
private theorem p33 : mobiusTreeCheck cg 1200001 1 279424 d33 = true := by decide +kernel

private abbrev d34 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 15
private theorem p34 : mobiusTreeCheck cg 1200001 1 279488 d34 = true := by decide +kernel

private def d32 : MobiusCertTree := .branch d33 d34
private def d28 : MobiusCertTree := .branch d29 d32
private def d20 : MobiusCertTree := .branch d21 d28
private def d4 : MobiusCertTree := .branch d5 d20
private abbrev d39 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 16
private theorem p39 : mobiusTreeCheck cg 1200001 1 279552 d39 = true := by decide +kernel

private abbrev d40 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 17
private theorem p40 : mobiusTreeCheck cg 1200001 1 279616 d40 = true := by decide +kernel

private def d38 : MobiusCertTree := .branch d39 d40
private abbrev d42 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 18
private theorem p42 : mobiusTreeCheck cg 1200001 1 279680 d42 = true := by decide +kernel

private abbrev d43 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 19
private theorem p43 : mobiusTreeCheck cg 1200001 1 279744 d43 = true := by decide +kernel

private def d41 : MobiusCertTree := .branch d42 d43
private def d37 : MobiusCertTree := .branch d38 d41
private abbrev d46 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 20
private theorem p46 : mobiusTreeCheck cg 1200001 1 279808 d46 = true := by decide +kernel

private abbrev d47 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 21
private theorem p47 : mobiusTreeCheck cg 1200001 1 279872 d47 = true := by decide +kernel

private def d45 : MobiusCertTree := .branch d46 d47
private abbrev d49 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 22
private theorem p49 : mobiusTreeCheck cg 1200001 1 279936 d49 = true := by decide +kernel

private abbrev d50 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 23
private theorem p50 : mobiusTreeCheck cg 1200001 1 280000 d50 = true := by decide +kernel

private def d48 : MobiusCertTree := .branch d49 d50
private def d44 : MobiusCertTree := .branch d45 d48
private def d36 : MobiusCertTree := .branch d37 d44
private abbrev d54 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 24
private theorem p54 : mobiusTreeCheck cg 1200001 1 280064 d54 = true := by decide +kernel

private abbrev d55 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 25
private theorem p55 : mobiusTreeCheck cg 1200001 1 280128 d55 = true := by decide +kernel

private def d53 : MobiusCertTree := .branch d54 d55
private abbrev d57 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 26
private theorem p57 : mobiusTreeCheck cg 1200001 1 280192 d57 = true := by decide +kernel

private abbrev d58 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 27
private theorem p58 : mobiusTreeCheck cg 1200001 1 280256 d58 = true := by decide +kernel

private def d56 : MobiusCertTree := .branch d57 d58
private def d52 : MobiusCertTree := .branch d53 d56
private abbrev d61 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 28
private theorem p61 : mobiusTreeCheck cg 1200001 1 280320 d61 = true := by decide +kernel

private abbrev d62 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 29
private theorem p62 : mobiusTreeCheck cg 1200001 1 280384 d62 = true := by decide +kernel

private def d60 : MobiusCertTree := .branch d61 d62
private abbrev d64 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 30
private theorem p64 : mobiusTreeCheck cg 1200001 1 280448 d64 = true := by decide +kernel

private abbrev d65 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 31
private theorem p65 : mobiusTreeCheck cg 1200001 1 280512 d65 = true := by decide +kernel

private def d63 : MobiusCertTree := .branch d64 d65
private def d59 : MobiusCertTree := .branch d60 d63
private def d51 : MobiusCertTree := .branch d52 d59
private def d35 : MobiusCertTree := .branch d36 d51
private def d3 : MobiusCertTree := .branch d4 d35
private abbrev d71 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 32
private theorem p71 : mobiusTreeCheck cg 1200001 1 280576 d71 = true := by decide +kernel

private abbrev d72 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 33
private theorem p72 : mobiusTreeCheck cg 1200001 1 280640 d72 = true := by decide +kernel

private def d70 : MobiusCertTree := .branch d71 d72
private abbrev d74 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 34
private theorem p74 : mobiusTreeCheck cg 1200001 1 280704 d74 = true := by decide +kernel

private abbrev d75 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 35
private theorem p75 : mobiusTreeCheck cg 1200001 1 280768 d75 = true := by decide +kernel

private def d73 : MobiusCertTree := .branch d74 d75
private def d69 : MobiusCertTree := .branch d70 d73
private abbrev d78 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 36
private theorem p78 : mobiusTreeCheck cg 1200001 1 280832 d78 = true := by decide +kernel

private abbrev d79 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 37
private theorem p79 : mobiusTreeCheck cg 1200001 1 280896 d79 = true := by decide +kernel

private def d77 : MobiusCertTree := .branch d78 d79
private abbrev d81 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 38
private theorem p81 : mobiusTreeCheck cg 1200001 1 280960 d81 = true := by decide +kernel

private abbrev d82 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 39
private theorem p82 : mobiusTreeCheck cg 1200001 1 281024 d82 = true := by decide +kernel

private def d80 : MobiusCertTree := .branch d81 d82
private def d76 : MobiusCertTree := .branch d77 d80
private def d68 : MobiusCertTree := .branch d69 d76
private abbrev d86 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 40
private theorem p86 : mobiusTreeCheck cg 1200001 1 281088 d86 = true := by decide +kernel

private abbrev d87 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 41
private theorem p87 : mobiusTreeCheck cg 1200001 1 281152 d87 = true := by decide +kernel

private def d85 : MobiusCertTree := .branch d86 d87
private abbrev d89 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 42
private theorem p89 : mobiusTreeCheck cg 1200001 1 281216 d89 = true := by decide +kernel

private abbrev d90 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 43
private theorem p90 : mobiusTreeCheck cg 1200001 1 281280 d90 = true := by decide +kernel

private def d88 : MobiusCertTree := .branch d89 d90
private def d84 : MobiusCertTree := .branch d85 d88
private abbrev d93 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 44
private theorem p93 : mobiusTreeCheck cg 1200001 1 281344 d93 = true := by decide +kernel

private abbrev d94 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 45
private theorem p94 : mobiusTreeCheck cg 1200001 1 281408 d94 = true := by decide +kernel

private def d92 : MobiusCertTree := .branch d93 d94
private abbrev d96 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 46
private theorem p96 : mobiusTreeCheck cg 1200001 1 281472 d96 = true := by decide +kernel

private abbrev d97 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 47
private theorem p97 : mobiusTreeCheck cg 1200001 1 281536 d97 = true := by decide +kernel

private def d95 : MobiusCertTree := .branch d96 d97
private def d91 : MobiusCertTree := .branch d92 d95
private def d83 : MobiusCertTree := .branch d84 d91
private def d67 : MobiusCertTree := .branch d68 d83
private abbrev d102 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 48
private theorem p102 : mobiusTreeCheck cg 1200001 1 281600 d102 = true := by decide +kernel

private abbrev d103 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 49
private theorem p103 : mobiusTreeCheck cg 1200001 1 281664 d103 = true := by decide +kernel

private def d101 : MobiusCertTree := .branch d102 d103
private abbrev d105 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 50
private theorem p105 : mobiusTreeCheck cg 1200001 1 281728 d105 = true := by decide +kernel

private abbrev d106 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 51
private theorem p106 : mobiusTreeCheck cg 1200001 1 281792 d106 = true := by decide +kernel

private def d104 : MobiusCertTree := .branch d105 d106
private def d100 : MobiusCertTree := .branch d101 d104
private abbrev d109 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 52
private theorem p109 : mobiusTreeCheck cg 1200001 1 281856 d109 = true := by decide +kernel

private abbrev d110 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 53
private theorem p110 : mobiusTreeCheck cg 1200001 1 281920 d110 = true := by decide +kernel

private def d108 : MobiusCertTree := .branch d109 d110
private abbrev d112 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 54
private theorem p112 : mobiusTreeCheck cg 1200001 1 281984 d112 = true := by decide +kernel

private abbrev d113 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 55
private theorem p113 : mobiusTreeCheck cg 1200001 1 282048 d113 = true := by decide +kernel

private def d111 : MobiusCertTree := .branch d112 d113
private def d107 : MobiusCertTree := .branch d108 d111
private def d99 : MobiusCertTree := .branch d100 d107
private abbrev d117 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 56
private theorem p117 : mobiusTreeCheck cg 1200001 1 282112 d117 = true := by decide +kernel

private abbrev d118 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 57
private theorem p118 : mobiusTreeCheck cg 1200001 1 282176 d118 = true := by decide +kernel

private def d116 : MobiusCertTree := .branch d117 d118
private abbrev d120 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 58
private theorem p120 : mobiusTreeCheck cg 1200001 1 282240 d120 = true := by decide +kernel

private abbrev d121 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 59
private theorem p121 : mobiusTreeCheck cg 1200001 1 282304 d121 = true := by decide +kernel

private def d119 : MobiusCertTree := .branch d120 d121
private def d115 : MobiusCertTree := .branch d116 d119
private abbrev d124 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 60
private theorem p124 : mobiusTreeCheck cg 1200001 1 282368 d124 = true := by decide +kernel

private abbrev d125 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 61
private theorem p125 : mobiusTreeCheck cg 1200001 1 282432 d125 = true := by decide +kernel

private def d123 : MobiusCertTree := .branch d124 d125
private abbrev d127 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 62
private theorem p127 : mobiusTreeCheck cg 1200001 1 282496 d127 = true := by decide +kernel

private abbrev d128 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 63
private theorem p128 : mobiusTreeCheck cg 1200001 1 282560 d128 = true := by decide +kernel

private def d126 : MobiusCertTree := .branch d127 d128
private def d122 : MobiusCertTree := .branch d123 d126
private def d114 : MobiusCertTree := .branch d115 d122
private def d98 : MobiusCertTree := .branch d99 d114
private def d66 : MobiusCertTree := .branch d67 d98
private def d2 : MobiusCertTree := .branch d3 d66
private abbrev d135 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 64
private theorem p135 : mobiusTreeCheck cg 1200001 1 282624 d135 = true := by decide +kernel

private abbrev d136 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 65
private theorem p136 : mobiusTreeCheck cg 1200001 1 282688 d136 = true := by decide +kernel

private def d134 : MobiusCertTree := .branch d135 d136
private abbrev d138 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 66
private theorem p138 : mobiusTreeCheck cg 1200001 1 282752 d138 = true := by decide +kernel

private abbrev d139 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 67
private theorem p139 : mobiusTreeCheck cg 1200001 1 282816 d139 = true := by decide +kernel

private def d137 : MobiusCertTree := .branch d138 d139
private def d133 : MobiusCertTree := .branch d134 d137
private abbrev d142 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 68
private theorem p142 : mobiusTreeCheck cg 1200001 1 282880 d142 = true := by decide +kernel

private abbrev d143 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 69
private theorem p143 : mobiusTreeCheck cg 1200001 1 282944 d143 = true := by decide +kernel

private def d141 : MobiusCertTree := .branch d142 d143
private abbrev d145 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 70
private theorem p145 : mobiusTreeCheck cg 1200001 1 283008 d145 = true := by decide +kernel

private abbrev d146 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 71
private theorem p146 : mobiusTreeCheck cg 1200001 1 283072 d146 = true := by decide +kernel

private def d144 : MobiusCertTree := .branch d145 d146
private def d140 : MobiusCertTree := .branch d141 d144
private def d132 : MobiusCertTree := .branch d133 d140
private abbrev d150 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 72
private theorem p150 : mobiusTreeCheck cg 1200001 1 283136 d150 = true := by decide +kernel

private abbrev d151 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 73
private theorem p151 : mobiusTreeCheck cg 1200001 1 283200 d151 = true := by decide +kernel

private def d149 : MobiusCertTree := .branch d150 d151
private abbrev d153 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 74
private theorem p153 : mobiusTreeCheck cg 1200001 1 283264 d153 = true := by decide +kernel

private abbrev d154 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 75
private theorem p154 : mobiusTreeCheck cg 1200001 1 283328 d154 = true := by decide +kernel

private def d152 : MobiusCertTree := .branch d153 d154
private def d148 : MobiusCertTree := .branch d149 d152
private abbrev d157 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 76
private theorem p157 : mobiusTreeCheck cg 1200001 1 283392 d157 = true := by decide +kernel

private abbrev d158 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 77
private theorem p158 : mobiusTreeCheck cg 1200001 1 283456 d158 = true := by decide +kernel

private def d156 : MobiusCertTree := .branch d157 d158
private abbrev d160 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 78
private theorem p160 : mobiusTreeCheck cg 1200001 1 283520 d160 = true := by decide +kernel

private abbrev d161 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 79
private theorem p161 : mobiusTreeCheck cg 1200001 1 283584 d161 = true := by decide +kernel

private def d159 : MobiusCertTree := .branch d160 d161
private def d155 : MobiusCertTree := .branch d156 d159
private def d147 : MobiusCertTree := .branch d148 d155
private def d131 : MobiusCertTree := .branch d132 d147
private abbrev d166 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 80
private theorem p166 : mobiusTreeCheck cg 1200001 1 283648 d166 = true := by decide +kernel

private abbrev d167 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 81
private theorem p167 : mobiusTreeCheck cg 1200001 1 283712 d167 = true := by decide +kernel

private def d165 : MobiusCertTree := .branch d166 d167
private abbrev d169 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 82
private theorem p169 : mobiusTreeCheck cg 1200001 1 283776 d169 = true := by decide +kernel

private abbrev d170 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 83
private theorem p170 : mobiusTreeCheck cg 1200001 1 283840 d170 = true := by decide +kernel

private def d168 : MobiusCertTree := .branch d169 d170
private def d164 : MobiusCertTree := .branch d165 d168
private abbrev d173 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 84
private theorem p173 : mobiusTreeCheck cg 1200001 1 283904 d173 = true := by decide +kernel

private abbrev d174 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 85
private theorem p174 : mobiusTreeCheck cg 1200001 1 283968 d174 = true := by decide +kernel

private def d172 : MobiusCertTree := .branch d173 d174
private abbrev d176 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 86
private theorem p176 : mobiusTreeCheck cg 1200001 1 284032 d176 = true := by decide +kernel

private abbrev d177 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 87
private theorem p177 : mobiusTreeCheck cg 1200001 1 284096 d177 = true := by decide +kernel

private def d175 : MobiusCertTree := .branch d176 d177
private def d171 : MobiusCertTree := .branch d172 d175
private def d163 : MobiusCertTree := .branch d164 d171
private abbrev d181 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 88
private theorem p181 : mobiusTreeCheck cg 1200001 1 284160 d181 = true := by decide +kernel

private abbrev d182 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 89
private theorem p182 : mobiusTreeCheck cg 1200001 1 284224 d182 = true := by decide +kernel

private def d180 : MobiusCertTree := .branch d181 d182
private abbrev d184 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 90
private theorem p184 : mobiusTreeCheck cg 1200001 1 284288 d184 = true := by decide +kernel

private abbrev d185 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 91
private theorem p185 : mobiusTreeCheck cg 1200001 1 284352 d185 = true := by decide +kernel

private def d183 : MobiusCertTree := .branch d184 d185
private def d179 : MobiusCertTree := .branch d180 d183
private abbrev d188 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 92
private theorem p188 : mobiusTreeCheck cg 1200001 1 284416 d188 = true := by decide +kernel

private abbrev d189 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 93
private theorem p189 : mobiusTreeCheck cg 1200001 1 284480 d189 = true := by decide +kernel

private def d187 : MobiusCertTree := .branch d188 d189
private abbrev d191 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 94
private theorem p191 : mobiusTreeCheck cg 1200001 1 284544 d191 = true := by decide +kernel

private abbrev d192 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 95
private theorem p192 : mobiusTreeCheck cg 1200001 1 284608 d192 = true := by decide +kernel

private def d190 : MobiusCertTree := .branch d191 d192
private def d186 : MobiusCertTree := .branch d187 d190
private def d178 : MobiusCertTree := .branch d179 d186
private def d162 : MobiusCertTree := .branch d163 d178
private def d130 : MobiusCertTree := .branch d131 d162
private abbrev d198 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 96
private theorem p198 : mobiusTreeCheck cg 1200001 1 284672 d198 = true := by decide +kernel

private abbrev d199 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 97
private theorem p199 : mobiusTreeCheck cg 1200001 1 284736 d199 = true := by decide +kernel

private def d197 : MobiusCertTree := .branch d198 d199
private abbrev d201 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 98
private theorem p201 : mobiusTreeCheck cg 1200001 1 284800 d201 = true := by decide +kernel

private abbrev d202 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 99
private theorem p202 : mobiusTreeCheck cg 1200001 1 284864 d202 = true := by decide +kernel

private def d200 : MobiusCertTree := .branch d201 d202
private def d196 : MobiusCertTree := .branch d197 d200
private abbrev d205 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 100
private theorem p205 : mobiusTreeCheck cg 1200001 1 284928 d205 = true := by decide +kernel

private abbrev d206 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 101
private theorem p206 : mobiusTreeCheck cg 1200001 1 284992 d206 = true := by decide +kernel

private def d204 : MobiusCertTree := .branch d205 d206
private abbrev d208 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 102
private theorem p208 : mobiusTreeCheck cg 1200001 1 285056 d208 = true := by decide +kernel

private abbrev d209 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 103
private theorem p209 : mobiusTreeCheck cg 1200001 1 285120 d209 = true := by decide +kernel

private def d207 : MobiusCertTree := .branch d208 d209
private def d203 : MobiusCertTree := .branch d204 d207
private def d195 : MobiusCertTree := .branch d196 d203
private abbrev d213 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 104
private theorem p213 : mobiusTreeCheck cg 1200001 1 285184 d213 = true := by decide +kernel

private abbrev d214 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 105
private theorem p214 : mobiusTreeCheck cg 1200001 1 285248 d214 = true := by decide +kernel

private def d212 : MobiusCertTree := .branch d213 d214
private abbrev d216 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 106
private theorem p216 : mobiusTreeCheck cg 1200001 1 285312 d216 = true := by decide +kernel

private abbrev d217 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 107
private theorem p217 : mobiusTreeCheck cg 1200001 1 285376 d217 = true := by decide +kernel

private def d215 : MobiusCertTree := .branch d216 d217
private def d211 : MobiusCertTree := .branch d212 d215
private abbrev d220 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 108
private theorem p220 : mobiusTreeCheck cg 1200001 1 285440 d220 = true := by decide +kernel

private abbrev d221 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 109
private theorem p221 : mobiusTreeCheck cg 1200001 1 285504 d221 = true := by decide +kernel

private def d219 : MobiusCertTree := .branch d220 d221
private abbrev d223 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 110
private theorem p223 : mobiusTreeCheck cg 1200001 1 285568 d223 = true := by decide +kernel

private abbrev d224 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 111
private theorem p224 : mobiusTreeCheck cg 1200001 1 285632 d224 = true := by decide +kernel

private def d222 : MobiusCertTree := .branch d223 d224
private def d218 : MobiusCertTree := .branch d219 d222
private def d210 : MobiusCertTree := .branch d211 d218
private def d194 : MobiusCertTree := .branch d195 d210
private abbrev d229 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 112
private theorem p229 : mobiusTreeCheck cg 1200001 1 285696 d229 = true := by decide +kernel

private abbrev d230 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 113
private theorem p230 : mobiusTreeCheck cg 1200001 1 285760 d230 = true := by decide +kernel

private def d228 : MobiusCertTree := .branch d229 d230
private abbrev d232 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 114
private theorem p232 : mobiusTreeCheck cg 1200001 1 285824 d232 = true := by decide +kernel

private abbrev d233 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 115
private theorem p233 : mobiusTreeCheck cg 1200001 1 285888 d233 = true := by decide +kernel

private def d231 : MobiusCertTree := .branch d232 d233
private def d227 : MobiusCertTree := .branch d228 d231
private abbrev d236 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 116
private theorem p236 : mobiusTreeCheck cg 1200001 1 285952 d236 = true := by decide +kernel

private abbrev d237 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 117
private theorem p237 : mobiusTreeCheck cg 1200001 1 286016 d237 = true := by decide +kernel

private def d235 : MobiusCertTree := .branch d236 d237
private abbrev d239 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 118
private theorem p239 : mobiusTreeCheck cg 1200001 1 286080 d239 = true := by decide +kernel

private abbrev d240 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 119
private theorem p240 : mobiusTreeCheck cg 1200001 1 286144 d240 = true := by decide +kernel

private def d238 : MobiusCertTree := .branch d239 d240
private def d234 : MobiusCertTree := .branch d235 d238
private def d226 : MobiusCertTree := .branch d227 d234
private abbrev d244 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 120
private theorem p244 : mobiusTreeCheck cg 1200001 1 286208 d244 = true := by decide +kernel

private abbrev d245 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 121
private theorem p245 : mobiusTreeCheck cg 1200001 1 286272 d245 = true := by decide +kernel

private def d243 : MobiusCertTree := .branch d244 d245
private abbrev d247 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 122
private theorem p247 : mobiusTreeCheck cg 1200001 1 286336 d247 = true := by decide +kernel

private abbrev d248 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 123
private theorem p248 : mobiusTreeCheck cg 1200001 1 286400 d248 = true := by decide +kernel

private def d246 : MobiusCertTree := .branch d247 d248
private def d242 : MobiusCertTree := .branch d243 d246
private abbrev d251 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 124
private theorem p251 : mobiusTreeCheck cg 1200001 1 286464 d251 = true := by decide +kernel

private abbrev d252 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 125
private theorem p252 : mobiusTreeCheck cg 1200001 1 286528 d252 = true := by decide +kernel

private def d250 : MobiusCertTree := .branch d251 d252
private abbrev d254 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 126
private theorem p254 : mobiusTreeCheck cg 1200001 1 286592 d254 = true := by decide +kernel

private abbrev d255 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock034 127
private theorem p255 : mobiusTreeCheck cg 1200001 1 286656 d255 = true := by decide +kernel

private def d253 : MobiusCertTree := .branch d254 d255
private def d249 : MobiusCertTree := .branch d250 d253
private def d241 : MobiusCertTree := .branch d242 d249
private def d225 : MobiusCertTree := .branch d226 d241
private def d193 : MobiusCertTree := .branch d194 d225
private def d129 : MobiusCertTree := .branch d130 d193
private def d1 : MobiusCertTree := .branch d2 d129
private abbrev d263 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 0
private theorem p263 : mobiusTreeCheck cg 1200001 1 286720 d263 = true := by decide +kernel

private abbrev d264 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 1
private theorem p264 : mobiusTreeCheck cg 1200001 1 286784 d264 = true := by decide +kernel

private def d262 : MobiusCertTree := .branch d263 d264
private abbrev d266 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 2
private theorem p266 : mobiusTreeCheck cg 1200001 1 286848 d266 = true := by decide +kernel

private abbrev d267 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 3
private theorem p267 : mobiusTreeCheck cg 1200001 1 286912 d267 = true := by decide +kernel

private def d265 : MobiusCertTree := .branch d266 d267
private def d261 : MobiusCertTree := .branch d262 d265
private abbrev d270 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 4
private theorem p270 : mobiusTreeCheck cg 1200001 1 286976 d270 = true := by decide +kernel

private abbrev d271 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 5
private theorem p271 : mobiusTreeCheck cg 1200001 1 287040 d271 = true := by decide +kernel

private def d269 : MobiusCertTree := .branch d270 d271
private abbrev d273 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 6
private theorem p273 : mobiusTreeCheck cg 1200001 1 287104 d273 = true := by decide +kernel

private abbrev d274 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 7
private theorem p274 : mobiusTreeCheck cg 1200001 1 287168 d274 = true := by decide +kernel

private def d272 : MobiusCertTree := .branch d273 d274
private def d268 : MobiusCertTree := .branch d269 d272
private def d260 : MobiusCertTree := .branch d261 d268
private abbrev d278 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 8
private theorem p278 : mobiusTreeCheck cg 1200001 1 287232 d278 = true := by decide +kernel

private abbrev d279 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 9
private theorem p279 : mobiusTreeCheck cg 1200001 1 287296 d279 = true := by decide +kernel

private def d277 : MobiusCertTree := .branch d278 d279
private abbrev d281 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 10
private theorem p281 : mobiusTreeCheck cg 1200001 1 287360 d281 = true := by decide +kernel

private abbrev d282 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 11
private theorem p282 : mobiusTreeCheck cg 1200001 1 287424 d282 = true := by decide +kernel

private def d280 : MobiusCertTree := .branch d281 d282
private def d276 : MobiusCertTree := .branch d277 d280
private abbrev d285 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 12
private theorem p285 : mobiusTreeCheck cg 1200001 1 287488 d285 = true := by decide +kernel

private abbrev d286 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 13
private theorem p286 : mobiusTreeCheck cg 1200001 1 287552 d286 = true := by decide +kernel

private def d284 : MobiusCertTree := .branch d285 d286
private abbrev d288 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 14
private theorem p288 : mobiusTreeCheck cg 1200001 1 287616 d288 = true := by decide +kernel

private abbrev d289 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 15
private theorem p289 : mobiusTreeCheck cg 1200001 1 287680 d289 = true := by decide +kernel

private def d287 : MobiusCertTree := .branch d288 d289
private def d283 : MobiusCertTree := .branch d284 d287
private def d275 : MobiusCertTree := .branch d276 d283
private def d259 : MobiusCertTree := .branch d260 d275
private abbrev d294 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 16
private theorem p294 : mobiusTreeCheck cg 1200001 1 287744 d294 = true := by decide +kernel

private abbrev d295 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 17
private theorem p295 : mobiusTreeCheck cg 1200001 1 287808 d295 = true := by decide +kernel

private def d293 : MobiusCertTree := .branch d294 d295
private abbrev d297 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 18
private theorem p297 : mobiusTreeCheck cg 1200001 1 287872 d297 = true := by decide +kernel

private abbrev d298 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 19
private theorem p298 : mobiusTreeCheck cg 1200001 1 287936 d298 = true := by decide +kernel

private def d296 : MobiusCertTree := .branch d297 d298
private def d292 : MobiusCertTree := .branch d293 d296
private abbrev d301 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 20
private theorem p301 : mobiusTreeCheck cg 1200001 1 288000 d301 = true := by decide +kernel

private abbrev d302 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 21
private theorem p302 : mobiusTreeCheck cg 1200001 1 288064 d302 = true := by decide +kernel

private def d300 : MobiusCertTree := .branch d301 d302
private abbrev d304 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 22
private theorem p304 : mobiusTreeCheck cg 1200001 1 288128 d304 = true := by decide +kernel

private abbrev d305 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 23
private theorem p305 : mobiusTreeCheck cg 1200001 1 288192 d305 = true := by decide +kernel

private def d303 : MobiusCertTree := .branch d304 d305
private def d299 : MobiusCertTree := .branch d300 d303
private def d291 : MobiusCertTree := .branch d292 d299
private abbrev d309 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 24
private theorem p309 : mobiusTreeCheck cg 1200001 1 288256 d309 = true := by decide +kernel

private abbrev d310 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 25
private theorem p310 : mobiusTreeCheck cg 1200001 1 288320 d310 = true := by decide +kernel

private def d308 : MobiusCertTree := .branch d309 d310
private abbrev d312 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 26
private theorem p312 : mobiusTreeCheck cg 1200001 1 288384 d312 = true := by decide +kernel

private abbrev d313 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 27
private theorem p313 : mobiusTreeCheck cg 1200001 1 288448 d313 = true := by decide +kernel

private def d311 : MobiusCertTree := .branch d312 d313
private def d307 : MobiusCertTree := .branch d308 d311
private abbrev d316 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 28
private theorem p316 : mobiusTreeCheck cg 1200001 1 288512 d316 = true := by decide +kernel

private abbrev d317 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 29
private theorem p317 : mobiusTreeCheck cg 1200001 1 288576 d317 = true := by decide +kernel

private def d315 : MobiusCertTree := .branch d316 d317
private abbrev d319 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 30
private theorem p319 : mobiusTreeCheck cg 1200001 1 288640 d319 = true := by decide +kernel

private abbrev d320 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 31
private theorem p320 : mobiusTreeCheck cg 1200001 1 288704 d320 = true := by decide +kernel

private def d318 : MobiusCertTree := .branch d319 d320
private def d314 : MobiusCertTree := .branch d315 d318
private def d306 : MobiusCertTree := .branch d307 d314
private def d290 : MobiusCertTree := .branch d291 d306
private def d258 : MobiusCertTree := .branch d259 d290
private abbrev d326 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 32
private theorem p326 : mobiusTreeCheck cg 1200001 1 288768 d326 = true := by decide +kernel

private abbrev d327 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 33
private theorem p327 : mobiusTreeCheck cg 1200001 1 288832 d327 = true := by decide +kernel

private def d325 : MobiusCertTree := .branch d326 d327
private abbrev d329 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 34
private theorem p329 : mobiusTreeCheck cg 1200001 1 288896 d329 = true := by decide +kernel

private abbrev d330 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 35
private theorem p330 : mobiusTreeCheck cg 1200001 1 288960 d330 = true := by decide +kernel

private def d328 : MobiusCertTree := .branch d329 d330
private def d324 : MobiusCertTree := .branch d325 d328
private abbrev d333 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 36
private theorem p333 : mobiusTreeCheck cg 1200001 1 289024 d333 = true := by decide +kernel

private abbrev d334 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 37
private theorem p334 : mobiusTreeCheck cg 1200001 1 289088 d334 = true := by decide +kernel

private def d332 : MobiusCertTree := .branch d333 d334
private abbrev d336 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 38
private theorem p336 : mobiusTreeCheck cg 1200001 1 289152 d336 = true := by decide +kernel

private abbrev d337 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 39
private theorem p337 : mobiusTreeCheck cg 1200001 1 289216 d337 = true := by decide +kernel

private def d335 : MobiusCertTree := .branch d336 d337
private def d331 : MobiusCertTree := .branch d332 d335
private def d323 : MobiusCertTree := .branch d324 d331
private abbrev d341 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 40
private theorem p341 : mobiusTreeCheck cg 1200001 1 289280 d341 = true := by decide +kernel

private abbrev d342 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 41
private theorem p342 : mobiusTreeCheck cg 1200001 1 289344 d342 = true := by decide +kernel

private def d340 : MobiusCertTree := .branch d341 d342
private abbrev d344 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 42
private theorem p344 : mobiusTreeCheck cg 1200001 1 289408 d344 = true := by decide +kernel

private abbrev d345 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 43
private theorem p345 : mobiusTreeCheck cg 1200001 1 289472 d345 = true := by decide +kernel

private def d343 : MobiusCertTree := .branch d344 d345
private def d339 : MobiusCertTree := .branch d340 d343
private abbrev d348 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 44
private theorem p348 : mobiusTreeCheck cg 1200001 1 289536 d348 = true := by decide +kernel

private abbrev d349 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 45
private theorem p349 : mobiusTreeCheck cg 1200001 1 289600 d349 = true := by decide +kernel

private def d347 : MobiusCertTree := .branch d348 d349
private abbrev d351 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 46
private theorem p351 : mobiusTreeCheck cg 1200001 1 289664 d351 = true := by decide +kernel

private abbrev d352 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 47
private theorem p352 : mobiusTreeCheck cg 1200001 1 289728 d352 = true := by decide +kernel

private def d350 : MobiusCertTree := .branch d351 d352
private def d346 : MobiusCertTree := .branch d347 d350
private def d338 : MobiusCertTree := .branch d339 d346
private def d322 : MobiusCertTree := .branch d323 d338
private abbrev d357 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 48
private theorem p357 : mobiusTreeCheck cg 1200001 1 289792 d357 = true := by decide +kernel

private abbrev d358 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 49
private theorem p358 : mobiusTreeCheck cg 1200001 1 289856 d358 = true := by decide +kernel

private def d356 : MobiusCertTree := .branch d357 d358
private abbrev d360 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 50
private theorem p360 : mobiusTreeCheck cg 1200001 1 289920 d360 = true := by decide +kernel

private abbrev d361 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 51
private theorem p361 : mobiusTreeCheck cg 1200001 1 289984 d361 = true := by decide +kernel

private def d359 : MobiusCertTree := .branch d360 d361
private def d355 : MobiusCertTree := .branch d356 d359
private abbrev d364 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 52
private theorem p364 : mobiusTreeCheck cg 1200001 1 290048 d364 = true := by decide +kernel

private abbrev d365 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 53
private theorem p365 : mobiusTreeCheck cg 1200001 1 290112 d365 = true := by decide +kernel

private def d363 : MobiusCertTree := .branch d364 d365
private abbrev d367 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 54
private theorem p367 : mobiusTreeCheck cg 1200001 1 290176 d367 = true := by decide +kernel

private abbrev d368 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 55
private theorem p368 : mobiusTreeCheck cg 1200001 1 290240 d368 = true := by decide +kernel

private def d366 : MobiusCertTree := .branch d367 d368
private def d362 : MobiusCertTree := .branch d363 d366
private def d354 : MobiusCertTree := .branch d355 d362
private abbrev d372 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 56
private theorem p372 : mobiusTreeCheck cg 1200001 1 290304 d372 = true := by decide +kernel

private abbrev d373 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 57
private theorem p373 : mobiusTreeCheck cg 1200001 1 290368 d373 = true := by decide +kernel

private def d371 : MobiusCertTree := .branch d372 d373
private abbrev d375 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 58
private theorem p375 : mobiusTreeCheck cg 1200001 1 290432 d375 = true := by decide +kernel

private abbrev d376 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 59
private theorem p376 : mobiusTreeCheck cg 1200001 1 290496 d376 = true := by decide +kernel

private def d374 : MobiusCertTree := .branch d375 d376
private def d370 : MobiusCertTree := .branch d371 d374
private abbrev d379 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 60
private theorem p379 : mobiusTreeCheck cg 1200001 1 290560 d379 = true := by decide +kernel

private abbrev d380 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 61
private theorem p380 : mobiusTreeCheck cg 1200001 1 290624 d380 = true := by decide +kernel

private def d378 : MobiusCertTree := .branch d379 d380
private abbrev d382 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 62
private theorem p382 : mobiusTreeCheck cg 1200001 1 290688 d382 = true := by decide +kernel

private abbrev d383 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 63
private theorem p383 : mobiusTreeCheck cg 1200001 1 290752 d383 = true := by decide +kernel

private def d381 : MobiusCertTree := .branch d382 d383
private def d377 : MobiusCertTree := .branch d378 d381
private def d369 : MobiusCertTree := .branch d370 d377
private def d353 : MobiusCertTree := .branch d354 d369
private def d321 : MobiusCertTree := .branch d322 d353
private def d257 : MobiusCertTree := .branch d258 d321
private abbrev d390 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 64
private theorem p390 : mobiusTreeCheck cg 1200001 1 290816 d390 = true := by decide +kernel

private abbrev d391 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 65
private theorem p391 : mobiusTreeCheck cg 1200001 1 290880 d391 = true := by decide +kernel

private def d389 : MobiusCertTree := .branch d390 d391
private abbrev d393 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 66
private theorem p393 : mobiusTreeCheck cg 1200001 1 290944 d393 = true := by decide +kernel

private abbrev d394 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 67
private theorem p394 : mobiusTreeCheck cg 1200001 1 291008 d394 = true := by decide +kernel

private def d392 : MobiusCertTree := .branch d393 d394
private def d388 : MobiusCertTree := .branch d389 d392
private abbrev d397 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 68
private theorem p397 : mobiusTreeCheck cg 1200001 1 291072 d397 = true := by decide +kernel

private abbrev d398 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 69
private theorem p398 : mobiusTreeCheck cg 1200001 1 291136 d398 = true := by decide +kernel

private def d396 : MobiusCertTree := .branch d397 d398
private abbrev d400 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 70
private theorem p400 : mobiusTreeCheck cg 1200001 1 291200 d400 = true := by decide +kernel

private abbrev d401 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 71
private theorem p401 : mobiusTreeCheck cg 1200001 1 291264 d401 = true := by decide +kernel

private def d399 : MobiusCertTree := .branch d400 d401
private def d395 : MobiusCertTree := .branch d396 d399
private def d387 : MobiusCertTree := .branch d388 d395
private abbrev d405 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 72
private theorem p405 : mobiusTreeCheck cg 1200001 1 291328 d405 = true := by decide +kernel

private abbrev d406 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 73
private theorem p406 : mobiusTreeCheck cg 1200001 1 291392 d406 = true := by decide +kernel

private def d404 : MobiusCertTree := .branch d405 d406
private abbrev d408 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 74
private theorem p408 : mobiusTreeCheck cg 1200001 1 291456 d408 = true := by decide +kernel

private abbrev d409 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 75
private theorem p409 : mobiusTreeCheck cg 1200001 1 291520 d409 = true := by decide +kernel

private def d407 : MobiusCertTree := .branch d408 d409
private def d403 : MobiusCertTree := .branch d404 d407
private abbrev d412 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 76
private theorem p412 : mobiusTreeCheck cg 1200001 1 291584 d412 = true := by decide +kernel

private abbrev d413 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 77
private theorem p413 : mobiusTreeCheck cg 1200001 1 291648 d413 = true := by decide +kernel

private def d411 : MobiusCertTree := .branch d412 d413
private abbrev d415 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 78
private theorem p415 : mobiusTreeCheck cg 1200001 1 291712 d415 = true := by decide +kernel

private abbrev d416 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 79
private theorem p416 : mobiusTreeCheck cg 1200001 1 291776 d416 = true := by decide +kernel

private def d414 : MobiusCertTree := .branch d415 d416
private def d410 : MobiusCertTree := .branch d411 d414
private def d402 : MobiusCertTree := .branch d403 d410
private def d386 : MobiusCertTree := .branch d387 d402
private abbrev d421 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 80
private theorem p421 : mobiusTreeCheck cg 1200001 1 291840 d421 = true := by decide +kernel

private abbrev d422 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 81
private theorem p422 : mobiusTreeCheck cg 1200001 1 291904 d422 = true := by decide +kernel

private def d420 : MobiusCertTree := .branch d421 d422
private abbrev d424 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 82
private theorem p424 : mobiusTreeCheck cg 1200001 1 291968 d424 = true := by decide +kernel

private abbrev d425 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 83
private theorem p425 : mobiusTreeCheck cg 1200001 1 292032 d425 = true := by decide +kernel

private def d423 : MobiusCertTree := .branch d424 d425
private def d419 : MobiusCertTree := .branch d420 d423
private abbrev d428 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 84
private theorem p428 : mobiusTreeCheck cg 1200001 1 292096 d428 = true := by decide +kernel

private abbrev d429 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 85
private theorem p429 : mobiusTreeCheck cg 1200001 1 292160 d429 = true := by decide +kernel

private def d427 : MobiusCertTree := .branch d428 d429
private abbrev d431 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 86
private theorem p431 : mobiusTreeCheck cg 1200001 1 292224 d431 = true := by decide +kernel

private abbrev d432 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 87
private theorem p432 : mobiusTreeCheck cg 1200001 1 292288 d432 = true := by decide +kernel

private def d430 : MobiusCertTree := .branch d431 d432
private def d426 : MobiusCertTree := .branch d427 d430
private def d418 : MobiusCertTree := .branch d419 d426
private abbrev d436 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 88
private theorem p436 : mobiusTreeCheck cg 1200001 1 292352 d436 = true := by decide +kernel

private abbrev d437 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 89
private theorem p437 : mobiusTreeCheck cg 1200001 1 292416 d437 = true := by decide +kernel

private def d435 : MobiusCertTree := .branch d436 d437
private abbrev d439 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 90
private theorem p439 : mobiusTreeCheck cg 1200001 1 292480 d439 = true := by decide +kernel

private abbrev d440 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 91
private theorem p440 : mobiusTreeCheck cg 1200001 1 292544 d440 = true := by decide +kernel

private def d438 : MobiusCertTree := .branch d439 d440
private def d434 : MobiusCertTree := .branch d435 d438
private abbrev d443 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 92
private theorem p443 : mobiusTreeCheck cg 1200001 1 292608 d443 = true := by decide +kernel

private abbrev d444 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 93
private theorem p444 : mobiusTreeCheck cg 1200001 1 292672 d444 = true := by decide +kernel

private def d442 : MobiusCertTree := .branch d443 d444
private abbrev d446 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 94
private theorem p446 : mobiusTreeCheck cg 1200001 1 292736 d446 = true := by decide +kernel

private abbrev d447 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 95
private theorem p447 : mobiusTreeCheck cg 1200001 1 292800 d447 = true := by decide +kernel

private def d445 : MobiusCertTree := .branch d446 d447
private def d441 : MobiusCertTree := .branch d442 d445
private def d433 : MobiusCertTree := .branch d434 d441
private def d417 : MobiusCertTree := .branch d418 d433
private def d385 : MobiusCertTree := .branch d386 d417
private abbrev d453 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 96
private theorem p453 : mobiusTreeCheck cg 1200001 1 292864 d453 = true := by decide +kernel

private abbrev d454 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 97
private theorem p454 : mobiusTreeCheck cg 1200001 1 292928 d454 = true := by decide +kernel

private def d452 : MobiusCertTree := .branch d453 d454
private abbrev d456 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 98
private theorem p456 : mobiusTreeCheck cg 1200001 1 292992 d456 = true := by decide +kernel

private abbrev d457 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 99
private theorem p457 : mobiusTreeCheck cg 1200001 1 293056 d457 = true := by decide +kernel

private def d455 : MobiusCertTree := .branch d456 d457
private def d451 : MobiusCertTree := .branch d452 d455
private abbrev d460 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 100
private theorem p460 : mobiusTreeCheck cg 1200001 1 293120 d460 = true := by decide +kernel

private abbrev d461 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 101
private theorem p461 : mobiusTreeCheck cg 1200001 1 293184 d461 = true := by decide +kernel

private def d459 : MobiusCertTree := .branch d460 d461
private abbrev d463 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 102
private theorem p463 : mobiusTreeCheck cg 1200001 1 293248 d463 = true := by decide +kernel

private abbrev d464 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 103
private theorem p464 : mobiusTreeCheck cg 1200001 1 293312 d464 = true := by decide +kernel

private def d462 : MobiusCertTree := .branch d463 d464
private def d458 : MobiusCertTree := .branch d459 d462
private def d450 : MobiusCertTree := .branch d451 d458
private abbrev d468 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 104
private theorem p468 : mobiusTreeCheck cg 1200001 1 293376 d468 = true := by decide +kernel

private abbrev d469 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 105
private theorem p469 : mobiusTreeCheck cg 1200001 1 293440 d469 = true := by decide +kernel

private def d467 : MobiusCertTree := .branch d468 d469
private abbrev d471 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 106
private theorem p471 : mobiusTreeCheck cg 1200001 1 293504 d471 = true := by decide +kernel

private abbrev d472 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 107
private theorem p472 : mobiusTreeCheck cg 1200001 1 293568 d472 = true := by decide +kernel

private def d470 : MobiusCertTree := .branch d471 d472
private def d466 : MobiusCertTree := .branch d467 d470
private abbrev d475 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 108
private theorem p475 : mobiusTreeCheck cg 1200001 1 293632 d475 = true := by decide +kernel

private abbrev d476 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 109
private theorem p476 : mobiusTreeCheck cg 1200001 1 293696 d476 = true := by decide +kernel

private def d474 : MobiusCertTree := .branch d475 d476
private abbrev d478 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 110
private theorem p478 : mobiusTreeCheck cg 1200001 1 293760 d478 = true := by decide +kernel

private abbrev d479 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 111
private theorem p479 : mobiusTreeCheck cg 1200001 1 293824 d479 = true := by decide +kernel

private def d477 : MobiusCertTree := .branch d478 d479
private def d473 : MobiusCertTree := .branch d474 d477
private def d465 : MobiusCertTree := .branch d466 d473
private def d449 : MobiusCertTree := .branch d450 d465
private abbrev d484 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 112
private theorem p484 : mobiusTreeCheck cg 1200001 1 293888 d484 = true := by decide +kernel

private abbrev d485 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 113
private theorem p485 : mobiusTreeCheck cg 1200001 1 293952 d485 = true := by decide +kernel

private def d483 : MobiusCertTree := .branch d484 d485
private abbrev d487 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 114
private theorem p487 : mobiusTreeCheck cg 1200001 1 294016 d487 = true := by decide +kernel

private abbrev d488 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 115
private theorem p488 : mobiusTreeCheck cg 1200001 1 294080 d488 = true := by decide +kernel

private def d486 : MobiusCertTree := .branch d487 d488
private def d482 : MobiusCertTree := .branch d483 d486
private abbrev d491 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 116
private theorem p491 : mobiusTreeCheck cg 1200001 1 294144 d491 = true := by decide +kernel

private abbrev d492 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 117
private theorem p492 : mobiusTreeCheck cg 1200001 1 294208 d492 = true := by decide +kernel

private def d490 : MobiusCertTree := .branch d491 d492
private abbrev d494 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 118
private theorem p494 : mobiusTreeCheck cg 1200001 1 294272 d494 = true := by decide +kernel

private abbrev d495 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 119
private theorem p495 : mobiusTreeCheck cg 1200001 1 294336 d495 = true := by decide +kernel

private def d493 : MobiusCertTree := .branch d494 d495
private def d489 : MobiusCertTree := .branch d490 d493
private def d481 : MobiusCertTree := .branch d482 d489
private abbrev d499 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 120
private theorem p499 : mobiusTreeCheck cg 1200001 1 294400 d499 = true := by decide +kernel

private abbrev d500 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 121
private theorem p500 : mobiusTreeCheck cg 1200001 1 294464 d500 = true := by decide +kernel

private def d498 : MobiusCertTree := .branch d499 d500
private abbrev d502 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 122
private theorem p502 : mobiusTreeCheck cg 1200001 1 294528 d502 = true := by decide +kernel

private abbrev d503 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 123
private theorem p503 : mobiusTreeCheck cg 1200001 1 294592 d503 = true := by decide +kernel

private def d501 : MobiusCertTree := .branch d502 d503
private def d497 : MobiusCertTree := .branch d498 d501
private abbrev d506 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 124
private theorem p506 : mobiusTreeCheck cg 1200001 1 294656 d506 = true := by decide +kernel

private abbrev d507 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 125
private theorem p507 : mobiusTreeCheck cg 1200001 1 294720 d507 = true := by decide +kernel

private def d505 : MobiusCertTree := .branch d506 d507
private abbrev d509 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 126
private theorem p509 : mobiusTreeCheck cg 1200001 1 294784 d509 = true := by decide +kernel

private abbrev d510 : MobiusCertTree := publishedLeaf 7 mobiusTableBlock035 127
private theorem p510 : mobiusTreeCheck cg 1200001 1 294848 d510 = true := by decide +kernel

private def d508 : MobiusCertTree := .branch d509 d510
private def d504 : MobiusCertTree := .branch d505 d508
private def d496 : MobiusCertTree := .branch d497 d504
private def d480 : MobiusCertTree := .branch d481 d496
private def d448 : MobiusCertTree := .branch d449 d480
private def d384 : MobiusCertTree := .branch d385 d448
private def d256 : MobiusCertTree := .branch d257 d384
private def d0 : MobiusCertTree := .branch d1 d256

private theorem combined : mobiusTreeCheck cg 1200001 9 278528 d0 = true :=
  (mobiusTreeCheck_join cg 1200001 8 278528 _ _ (mobiusTreeCheck_join cg 1200001 7 278528 _ _ (mobiusTreeCheck_join cg 1200001 6 278528 _ _ (mobiusTreeCheck_join cg 1200001 5 278528 _ _ (mobiusTreeCheck_join cg 1200001 4 278528 _ _ (mobiusTreeCheck_join cg 1200001 3 278528 _ _ (mobiusTreeCheck_join cg 1200001 2 278528 _ _ (mobiusTreeCheck_join cg 1200001 1 278528 _ _ p8 p9) (mobiusTreeCheck_join cg 1200001 1 278656 _ _ p11 p12)) (mobiusTreeCheck_join cg 1200001 2 278784 _ _ (mobiusTreeCheck_join cg 1200001 1 278784 _ _ p15 p16) (mobiusTreeCheck_join cg 1200001 1 278912 _ _ p18 p19))) (mobiusTreeCheck_join cg 1200001 3 279040 _ _ (mobiusTreeCheck_join cg 1200001 2 279040 _ _ (mobiusTreeCheck_join cg 1200001 1 279040 _ _ p23 p24) (mobiusTreeCheck_join cg 1200001 1 279168 _ _ p26 p27)) (mobiusTreeCheck_join cg 1200001 2 279296 _ _ (mobiusTreeCheck_join cg 1200001 1 279296 _ _ p30 p31) (mobiusTreeCheck_join cg 1200001 1 279424 _ _ p33 p34)))) (mobiusTreeCheck_join cg 1200001 4 279552 _ _ (mobiusTreeCheck_join cg 1200001 3 279552 _ _ (mobiusTreeCheck_join cg 1200001 2 279552 _ _ (mobiusTreeCheck_join cg 1200001 1 279552 _ _ p39 p40) (mobiusTreeCheck_join cg 1200001 1 279680 _ _ p42 p43)) (mobiusTreeCheck_join cg 1200001 2 279808 _ _ (mobiusTreeCheck_join cg 1200001 1 279808 _ _ p46 p47) (mobiusTreeCheck_join cg 1200001 1 279936 _ _ p49 p50))) (mobiusTreeCheck_join cg 1200001 3 280064 _ _ (mobiusTreeCheck_join cg 1200001 2 280064 _ _ (mobiusTreeCheck_join cg 1200001 1 280064 _ _ p54 p55) (mobiusTreeCheck_join cg 1200001 1 280192 _ _ p57 p58)) (mobiusTreeCheck_join cg 1200001 2 280320 _ _ (mobiusTreeCheck_join cg 1200001 1 280320 _ _ p61 p62) (mobiusTreeCheck_join cg 1200001 1 280448 _ _ p64 p65))))) (mobiusTreeCheck_join cg 1200001 5 280576 _ _ (mobiusTreeCheck_join cg 1200001 4 280576 _ _ (mobiusTreeCheck_join cg 1200001 3 280576 _ _ (mobiusTreeCheck_join cg 1200001 2 280576 _ _ (mobiusTreeCheck_join cg 1200001 1 280576 _ _ p71 p72) (mobiusTreeCheck_join cg 1200001 1 280704 _ _ p74 p75)) (mobiusTreeCheck_join cg 1200001 2 280832 _ _ (mobiusTreeCheck_join cg 1200001 1 280832 _ _ p78 p79) (mobiusTreeCheck_join cg 1200001 1 280960 _ _ p81 p82))) (mobiusTreeCheck_join cg 1200001 3 281088 _ _ (mobiusTreeCheck_join cg 1200001 2 281088 _ _ (mobiusTreeCheck_join cg 1200001 1 281088 _ _ p86 p87) (mobiusTreeCheck_join cg 1200001 1 281216 _ _ p89 p90)) (mobiusTreeCheck_join cg 1200001 2 281344 _ _ (mobiusTreeCheck_join cg 1200001 1 281344 _ _ p93 p94) (mobiusTreeCheck_join cg 1200001 1 281472 _ _ p96 p97)))) (mobiusTreeCheck_join cg 1200001 4 281600 _ _ (mobiusTreeCheck_join cg 1200001 3 281600 _ _ (mobiusTreeCheck_join cg 1200001 2 281600 _ _ (mobiusTreeCheck_join cg 1200001 1 281600 _ _ p102 p103) (mobiusTreeCheck_join cg 1200001 1 281728 _ _ p105 p106)) (mobiusTreeCheck_join cg 1200001 2 281856 _ _ (mobiusTreeCheck_join cg 1200001 1 281856 _ _ p109 p110) (mobiusTreeCheck_join cg 1200001 1 281984 _ _ p112 p113))) (mobiusTreeCheck_join cg 1200001 3 282112 _ _ (mobiusTreeCheck_join cg 1200001 2 282112 _ _ (mobiusTreeCheck_join cg 1200001 1 282112 _ _ p117 p118) (mobiusTreeCheck_join cg 1200001 1 282240 _ _ p120 p121)) (mobiusTreeCheck_join cg 1200001 2 282368 _ _ (mobiusTreeCheck_join cg 1200001 1 282368 _ _ p124 p125) (mobiusTreeCheck_join cg 1200001 1 282496 _ _ p127 p128)))))) (mobiusTreeCheck_join cg 1200001 6 282624 _ _ (mobiusTreeCheck_join cg 1200001 5 282624 _ _ (mobiusTreeCheck_join cg 1200001 4 282624 _ _ (mobiusTreeCheck_join cg 1200001 3 282624 _ _ (mobiusTreeCheck_join cg 1200001 2 282624 _ _ (mobiusTreeCheck_join cg 1200001 1 282624 _ _ p135 p136) (mobiusTreeCheck_join cg 1200001 1 282752 _ _ p138 p139)) (mobiusTreeCheck_join cg 1200001 2 282880 _ _ (mobiusTreeCheck_join cg 1200001 1 282880 _ _ p142 p143) (mobiusTreeCheck_join cg 1200001 1 283008 _ _ p145 p146))) (mobiusTreeCheck_join cg 1200001 3 283136 _ _ (mobiusTreeCheck_join cg 1200001 2 283136 _ _ (mobiusTreeCheck_join cg 1200001 1 283136 _ _ p150 p151) (mobiusTreeCheck_join cg 1200001 1 283264 _ _ p153 p154)) (mobiusTreeCheck_join cg 1200001 2 283392 _ _ (mobiusTreeCheck_join cg 1200001 1 283392 _ _ p157 p158) (mobiusTreeCheck_join cg 1200001 1 283520 _ _ p160 p161)))) (mobiusTreeCheck_join cg 1200001 4 283648 _ _ (mobiusTreeCheck_join cg 1200001 3 283648 _ _ (mobiusTreeCheck_join cg 1200001 2 283648 _ _ (mobiusTreeCheck_join cg 1200001 1 283648 _ _ p166 p167) (mobiusTreeCheck_join cg 1200001 1 283776 _ _ p169 p170)) (mobiusTreeCheck_join cg 1200001 2 283904 _ _ (mobiusTreeCheck_join cg 1200001 1 283904 _ _ p173 p174) (mobiusTreeCheck_join cg 1200001 1 284032 _ _ p176 p177))) (mobiusTreeCheck_join cg 1200001 3 284160 _ _ (mobiusTreeCheck_join cg 1200001 2 284160 _ _ (mobiusTreeCheck_join cg 1200001 1 284160 _ _ p181 p182) (mobiusTreeCheck_join cg 1200001 1 284288 _ _ p184 p185)) (mobiusTreeCheck_join cg 1200001 2 284416 _ _ (mobiusTreeCheck_join cg 1200001 1 284416 _ _ p188 p189) (mobiusTreeCheck_join cg 1200001 1 284544 _ _ p191 p192))))) (mobiusTreeCheck_join cg 1200001 5 284672 _ _ (mobiusTreeCheck_join cg 1200001 4 284672 _ _ (mobiusTreeCheck_join cg 1200001 3 284672 _ _ (mobiusTreeCheck_join cg 1200001 2 284672 _ _ (mobiusTreeCheck_join cg 1200001 1 284672 _ _ p198 p199) (mobiusTreeCheck_join cg 1200001 1 284800 _ _ p201 p202)) (mobiusTreeCheck_join cg 1200001 2 284928 _ _ (mobiusTreeCheck_join cg 1200001 1 284928 _ _ p205 p206) (mobiusTreeCheck_join cg 1200001 1 285056 _ _ p208 p209))) (mobiusTreeCheck_join cg 1200001 3 285184 _ _ (mobiusTreeCheck_join cg 1200001 2 285184 _ _ (mobiusTreeCheck_join cg 1200001 1 285184 _ _ p213 p214) (mobiusTreeCheck_join cg 1200001 1 285312 _ _ p216 p217)) (mobiusTreeCheck_join cg 1200001 2 285440 _ _ (mobiusTreeCheck_join cg 1200001 1 285440 _ _ p220 p221) (mobiusTreeCheck_join cg 1200001 1 285568 _ _ p223 p224)))) (mobiusTreeCheck_join cg 1200001 4 285696 _ _ (mobiusTreeCheck_join cg 1200001 3 285696 _ _ (mobiusTreeCheck_join cg 1200001 2 285696 _ _ (mobiusTreeCheck_join cg 1200001 1 285696 _ _ p229 p230) (mobiusTreeCheck_join cg 1200001 1 285824 _ _ p232 p233)) (mobiusTreeCheck_join cg 1200001 2 285952 _ _ (mobiusTreeCheck_join cg 1200001 1 285952 _ _ p236 p237) (mobiusTreeCheck_join cg 1200001 1 286080 _ _ p239 p240))) (mobiusTreeCheck_join cg 1200001 3 286208 _ _ (mobiusTreeCheck_join cg 1200001 2 286208 _ _ (mobiusTreeCheck_join cg 1200001 1 286208 _ _ p244 p245) (mobiusTreeCheck_join cg 1200001 1 286336 _ _ p247 p248)) (mobiusTreeCheck_join cg 1200001 2 286464 _ _ (mobiusTreeCheck_join cg 1200001 1 286464 _ _ p251 p252) (mobiusTreeCheck_join cg 1200001 1 286592 _ _ p254 p255))))))) (mobiusTreeCheck_join cg 1200001 7 286720 _ _ (mobiusTreeCheck_join cg 1200001 6 286720 _ _ (mobiusTreeCheck_join cg 1200001 5 286720 _ _ (mobiusTreeCheck_join cg 1200001 4 286720 _ _ (mobiusTreeCheck_join cg 1200001 3 286720 _ _ (mobiusTreeCheck_join cg 1200001 2 286720 _ _ (mobiusTreeCheck_join cg 1200001 1 286720 _ _ p263 p264) (mobiusTreeCheck_join cg 1200001 1 286848 _ _ p266 p267)) (mobiusTreeCheck_join cg 1200001 2 286976 _ _ (mobiusTreeCheck_join cg 1200001 1 286976 _ _ p270 p271) (mobiusTreeCheck_join cg 1200001 1 287104 _ _ p273 p274))) (mobiusTreeCheck_join cg 1200001 3 287232 _ _ (mobiusTreeCheck_join cg 1200001 2 287232 _ _ (mobiusTreeCheck_join cg 1200001 1 287232 _ _ p278 p279) (mobiusTreeCheck_join cg 1200001 1 287360 _ _ p281 p282)) (mobiusTreeCheck_join cg 1200001 2 287488 _ _ (mobiusTreeCheck_join cg 1200001 1 287488 _ _ p285 p286) (mobiusTreeCheck_join cg 1200001 1 287616 _ _ p288 p289)))) (mobiusTreeCheck_join cg 1200001 4 287744 _ _ (mobiusTreeCheck_join cg 1200001 3 287744 _ _ (mobiusTreeCheck_join cg 1200001 2 287744 _ _ (mobiusTreeCheck_join cg 1200001 1 287744 _ _ p294 p295) (mobiusTreeCheck_join cg 1200001 1 287872 _ _ p297 p298)) (mobiusTreeCheck_join cg 1200001 2 288000 _ _ (mobiusTreeCheck_join cg 1200001 1 288000 _ _ p301 p302) (mobiusTreeCheck_join cg 1200001 1 288128 _ _ p304 p305))) (mobiusTreeCheck_join cg 1200001 3 288256 _ _ (mobiusTreeCheck_join cg 1200001 2 288256 _ _ (mobiusTreeCheck_join cg 1200001 1 288256 _ _ p309 p310) (mobiusTreeCheck_join cg 1200001 1 288384 _ _ p312 p313)) (mobiusTreeCheck_join cg 1200001 2 288512 _ _ (mobiusTreeCheck_join cg 1200001 1 288512 _ _ p316 p317) (mobiusTreeCheck_join cg 1200001 1 288640 _ _ p319 p320))))) (mobiusTreeCheck_join cg 1200001 5 288768 _ _ (mobiusTreeCheck_join cg 1200001 4 288768 _ _ (mobiusTreeCheck_join cg 1200001 3 288768 _ _ (mobiusTreeCheck_join cg 1200001 2 288768 _ _ (mobiusTreeCheck_join cg 1200001 1 288768 _ _ p326 p327) (mobiusTreeCheck_join cg 1200001 1 288896 _ _ p329 p330)) (mobiusTreeCheck_join cg 1200001 2 289024 _ _ (mobiusTreeCheck_join cg 1200001 1 289024 _ _ p333 p334) (mobiusTreeCheck_join cg 1200001 1 289152 _ _ p336 p337))) (mobiusTreeCheck_join cg 1200001 3 289280 _ _ (mobiusTreeCheck_join cg 1200001 2 289280 _ _ (mobiusTreeCheck_join cg 1200001 1 289280 _ _ p341 p342) (mobiusTreeCheck_join cg 1200001 1 289408 _ _ p344 p345)) (mobiusTreeCheck_join cg 1200001 2 289536 _ _ (mobiusTreeCheck_join cg 1200001 1 289536 _ _ p348 p349) (mobiusTreeCheck_join cg 1200001 1 289664 _ _ p351 p352)))) (mobiusTreeCheck_join cg 1200001 4 289792 _ _ (mobiusTreeCheck_join cg 1200001 3 289792 _ _ (mobiusTreeCheck_join cg 1200001 2 289792 _ _ (mobiusTreeCheck_join cg 1200001 1 289792 _ _ p357 p358) (mobiusTreeCheck_join cg 1200001 1 289920 _ _ p360 p361)) (mobiusTreeCheck_join cg 1200001 2 290048 _ _ (mobiusTreeCheck_join cg 1200001 1 290048 _ _ p364 p365) (mobiusTreeCheck_join cg 1200001 1 290176 _ _ p367 p368))) (mobiusTreeCheck_join cg 1200001 3 290304 _ _ (mobiusTreeCheck_join cg 1200001 2 290304 _ _ (mobiusTreeCheck_join cg 1200001 1 290304 _ _ p372 p373) (mobiusTreeCheck_join cg 1200001 1 290432 _ _ p375 p376)) (mobiusTreeCheck_join cg 1200001 2 290560 _ _ (mobiusTreeCheck_join cg 1200001 1 290560 _ _ p379 p380) (mobiusTreeCheck_join cg 1200001 1 290688 _ _ p382 p383)))))) (mobiusTreeCheck_join cg 1200001 6 290816 _ _ (mobiusTreeCheck_join cg 1200001 5 290816 _ _ (mobiusTreeCheck_join cg 1200001 4 290816 _ _ (mobiusTreeCheck_join cg 1200001 3 290816 _ _ (mobiusTreeCheck_join cg 1200001 2 290816 _ _ (mobiusTreeCheck_join cg 1200001 1 290816 _ _ p390 p391) (mobiusTreeCheck_join cg 1200001 1 290944 _ _ p393 p394)) (mobiusTreeCheck_join cg 1200001 2 291072 _ _ (mobiusTreeCheck_join cg 1200001 1 291072 _ _ p397 p398) (mobiusTreeCheck_join cg 1200001 1 291200 _ _ p400 p401))) (mobiusTreeCheck_join cg 1200001 3 291328 _ _ (mobiusTreeCheck_join cg 1200001 2 291328 _ _ (mobiusTreeCheck_join cg 1200001 1 291328 _ _ p405 p406) (mobiusTreeCheck_join cg 1200001 1 291456 _ _ p408 p409)) (mobiusTreeCheck_join cg 1200001 2 291584 _ _ (mobiusTreeCheck_join cg 1200001 1 291584 _ _ p412 p413) (mobiusTreeCheck_join cg 1200001 1 291712 _ _ p415 p416)))) (mobiusTreeCheck_join cg 1200001 4 291840 _ _ (mobiusTreeCheck_join cg 1200001 3 291840 _ _ (mobiusTreeCheck_join cg 1200001 2 291840 _ _ (mobiusTreeCheck_join cg 1200001 1 291840 _ _ p421 p422) (mobiusTreeCheck_join cg 1200001 1 291968 _ _ p424 p425)) (mobiusTreeCheck_join cg 1200001 2 292096 _ _ (mobiusTreeCheck_join cg 1200001 1 292096 _ _ p428 p429) (mobiusTreeCheck_join cg 1200001 1 292224 _ _ p431 p432))) (mobiusTreeCheck_join cg 1200001 3 292352 _ _ (mobiusTreeCheck_join cg 1200001 2 292352 _ _ (mobiusTreeCheck_join cg 1200001 1 292352 _ _ p436 p437) (mobiusTreeCheck_join cg 1200001 1 292480 _ _ p439 p440)) (mobiusTreeCheck_join cg 1200001 2 292608 _ _ (mobiusTreeCheck_join cg 1200001 1 292608 _ _ p443 p444) (mobiusTreeCheck_join cg 1200001 1 292736 _ _ p446 p447))))) (mobiusTreeCheck_join cg 1200001 5 292864 _ _ (mobiusTreeCheck_join cg 1200001 4 292864 _ _ (mobiusTreeCheck_join cg 1200001 3 292864 _ _ (mobiusTreeCheck_join cg 1200001 2 292864 _ _ (mobiusTreeCheck_join cg 1200001 1 292864 _ _ p453 p454) (mobiusTreeCheck_join cg 1200001 1 292992 _ _ p456 p457)) (mobiusTreeCheck_join cg 1200001 2 293120 _ _ (mobiusTreeCheck_join cg 1200001 1 293120 _ _ p460 p461) (mobiusTreeCheck_join cg 1200001 1 293248 _ _ p463 p464))) (mobiusTreeCheck_join cg 1200001 3 293376 _ _ (mobiusTreeCheck_join cg 1200001 2 293376 _ _ (mobiusTreeCheck_join cg 1200001 1 293376 _ _ p468 p469) (mobiusTreeCheck_join cg 1200001 1 293504 _ _ p471 p472)) (mobiusTreeCheck_join cg 1200001 2 293632 _ _ (mobiusTreeCheck_join cg 1200001 1 293632 _ _ p475 p476) (mobiusTreeCheck_join cg 1200001 1 293760 _ _ p478 p479)))) (mobiusTreeCheck_join cg 1200001 4 293888 _ _ (mobiusTreeCheck_join cg 1200001 3 293888 _ _ (mobiusTreeCheck_join cg 1200001 2 293888 _ _ (mobiusTreeCheck_join cg 1200001 1 293888 _ _ p484 p485) (mobiusTreeCheck_join cg 1200001 1 294016 _ _ p487 p488)) (mobiusTreeCheck_join cg 1200001 2 294144 _ _ (mobiusTreeCheck_join cg 1200001 1 294144 _ _ p491 p492) (mobiusTreeCheck_join cg 1200001 1 294272 _ _ p494 p495))) (mobiusTreeCheck_join cg 1200001 3 294400 _ _ (mobiusTreeCheck_join cg 1200001 2 294400 _ _ (mobiusTreeCheck_join cg 1200001 1 294400 _ _ p499 p500) (mobiusTreeCheck_join cg 1200001 1 294528 _ _ p502 p503)) (mobiusTreeCheck_join cg 1200001 2 294656 _ _ (mobiusTreeCheck_join cg 1200001 1 294656 _ _ p506 p507) (mobiusTreeCheck_join cg 1200001 1 294784 _ _ p509 p510))))))))

end Helfgott

open Helfgott
theorem solution : mobiusTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1200001 9 278528 (MobiusCertTree.branch mobiusTableBlock034 mobiusTableBlock035) = true := Helfgott.combined

#print axioms solution
